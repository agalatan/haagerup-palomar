/- Copyright (c) 2026 Alin Galatan. Released under Apache 2.0 license. -/
module

public import Haagerup.ChiMassCheck

@[expose] public section

/-!
# Bounded kernel evaluations for the smoothed energy computation

A checkpoint consists of the packed change-of-basis columns, the packed inner
products, and the partial energies after successive ranges of the outer index
`p`. The latter need only two endpoints per degree and per range. There is no
table of all outer amplitudes. Each range can be checked in a separate theorem.
-/

set_option warningAsError true
set_option exponentiation.threshold 2048

namespace Haagerup.ChiPacked.Batch
open HaagerupKernel HaagerupKernel.Cell

/-- Prefix of a finite collection of successful Boolean checks. -/
def Done (f : ℕ → Bool) (n : ℕ) : Prop := ∀ i < n, f i = true

def segment (f : ℕ → Bool) (lo hi : ℕ) : Bool :=
  allBelow (fun t => f (lo+t)) (hi-lo)

theorem start (f : ℕ → Bool) : Done f 0 := fun _ h => False.elim (Nat.not_lt_zero _ h)

theorem extend {f : ℕ → Bool} {lo hi : ℕ}
    (h : Done f lo) (h' : segment f lo hi = true) : Done f hi := by
  intro i hi'
  by_cases hl : i < lo
  · exact h i hl
  have hv := (allBelow_spec _ _).mp h' (i-lo) (by omega)
  rwa [Nat.add_sub_of_le (by omega : lo ≤ i)] at hv

/-- One complete vector of packed columns at degree `k`. -/
def Columns (k : ℕ) (X : ℕ → ℤ) : Prop := ∀ j < 252, X j = row k j

theorem initial : Columns 0 (row 0) := fun _ _ => rfl

def checkCol (k : ℕ) (X Y : ℕ → ℤ) (j : ℕ) : Bool :=
  Y j == update k (if j = 0 then 0 else X (j-1)) (X j)

theorem advance {k : ℕ} {X Y : ℕ → ℤ} (hx : Columns k X)
    (hy : Done (checkCol k X Y) 252) : Columns (k+1) Y := by
  intro j hj
  have h := eq_of_beq (hy j hj)
  change Y j = update k (if j = 0 then 0 else X (j-1)) (X j) at h
  rw [hx j hj, hx (j-1) (by omega)] at h
  exact h

private theorem sum_congr {f g : ℕ → ℤ} {n : ℕ} (h : ∀ i < n, f i = g i) :
    sumInt n f = sumInt n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumInt, sumInt, ih (fun i hi => h i (by omega)), h n (by omega)]

/-- Checkpoint data local to a single degree. Each pair of inner rows stores all `q`. -/
structure Data where
  re : ℕ → ℤ
  im : ℕ → ℤ
  sums : ℕ → ℕ → Ival

noncomputable section

def innerRow (k : ℕ) (X : ℕ → ℤ) (g : ℕ → ℕ → ℤ) (i : ℕ) : ℤ :=
  down 1536 752 (k+1) (2^751) (2^783) (band k i fun j =>
    evalAt j fun t => restrict g i t * X t)

def checkInner (k : ℕ) (X : ℕ → ℤ) (r s : ℕ → ℕ → ℤ) (D : Data) (i : ℕ) : Bool :=
  D.re i == innerRow k X r i && D.im i == innerRow k X s i

def Prepared (k : ℕ) (r s : ℕ → ℕ → ℤ) (D : Data) : Prop :=
  ∀ i < k+2, D.re i = manyInner k (restrict r) i ∧ D.im i = manyInner k (restrict s) i

private theorem inner_eq {k : ℕ} {X : ℕ → ℤ} (hk : k ≤ 250) (hx : Columns k X)
    (g : ℕ → ℕ → ℤ) (i : ℕ) :
    innerRow k X g i = manyInner k (restrict g) i := by
  unfold innerRow manyInner band
  apply congrArg (down 1536 752 (k+1) (2^751) (2^783))
  refine sum_congr fun j hj => ?_
  change restrict g i (i-18+j) * X (i-18+j) = restrict g i (i-18+j) * row k (i-18+j)
  change j < min (k+1) (i+18) - (i-18) at hj
  rw [hx _ (by omega)]

theorem prepare {k : ℕ} {X : ℕ → ℤ} {r s : ℕ → ℕ → ℤ} {D : Data}
    (hk : k ≤ 250) (hx : Columns k X) (h : Done (checkInner k X r s D) (k+2)) :
    Prepared k r s D := by
  intro i hi
  have t := h i hi
  simpa only [checkInner, Bool.and_eq_true, beq_iff_eq, inner_eq hk hx] using t

def outerRow (k : ℕ) (Y T : ℕ → ℤ) (p : ℕ) : ℤ :=
  sumInt (k+2) fun i => evalAt i fun t =>
    lane 1536 (k+2) p (2^767) (Y t) * T t

def value (k : ℕ) (Y T : ℕ → ℤ) (p q : ℕ) : ℤ :=
  (lane 1536 (k+1) q (2^1295) (evalAt p (outerRow k Y T)) + 2^239) / 2^240

private theorem value_eq {k : ℕ} {Y T : ℕ → ℤ} {r : ℕ → ℕ → ℤ}
    (hk : k ≤ 250) (hy : Columns (k+1) Y) (ht : ∀ i < k+2, T i = manyInner k r i)
    (p q : ℕ) : value k Y T p q = amplitude k r p q := by
  have eq : outerRow k Y T p = manyOuter k r p := by
    refine sum_congr fun i hi => ?_
    change lane 1536 (k+2) p (2^767) (Y i) * T i =
      lane 1536 (k+2) p (2^767) (row (k+1) i) * manyInner k r i
    rw [hy i (by omega), ht i hi]
  change (lane _ _ _ _ (outerRow k Y T p) + (2:ℤ)^239) / 2^240 = _
  rw [eq]
  rfl

def item (k : ℕ) (Y : ℕ → ℤ) (D : Data) (d p : ℕ) : Ival :=
  let q := d-p
  if p ≤ k+1 ∧ q ≤ k then
    box k (bin (k+1) (k+1-p) * bin k (k-q))
      (value k Y D.re p q) (2^509) (value k Y D.im p q) (2^509)
  else zeroI

private theorem item_eq {k : ℕ} {Y : ℕ → ℤ} {r s : ℕ → ℕ → ℤ} {D : Data}
    (hk : k ≤ 250) (hy : Columns (k+1) Y) (ht : Prepared k r s D)
    (d : ℕ) : item k Y D d = term k r s d := by
  funext p
  unfold item term
  dsimp only
  rw [value_eq hk hy (fun i hi => (ht i hi).1), value_eq hk hy (fun i hi => (ht i hi).2)]



private theorem sum_append (f : ℕ → Ival) (a b : ℕ) :
    sumIval (a+b) f = addI (sumIval a f) (sumIval b fun i => f (a+i)) := by
  induction b with
  | zero => simp [sumIval, addI, zeroI]
  | succ b ih =>
    rw [Nat.add_succ, sumIval, sumIval, ih]
    simp only [addI, Int.add_assoc]


/-- Prefix sums truncated at a common `p` boundary for all output degrees. -/
def Prefix (k : ℕ) (r s : ℕ → ℕ → ℤ) (stop : ℕ) (v : ℕ → Ival) : Prop :=
  ∀ d < retained k, v d = sumIval (min stop (d+1)) (term k r s d)

theorem empty (k : ℕ) (r s : ℕ → ℕ → ℤ) : Prefix k r s 0 (fun _ => zeroI) := by
  intro d _
  rw [Nat.zero_min, sumIval]

def equal (u v : Ival) : Bool := u.lo == v.lo && u.hi == v.hi

private theorem equal_spec {u v : Ival} (h : equal u v = true) : u = v := by
  cases u
  cases v
  simpa only [equal, Bool.and_eq_true, beq_iff_eq, Ival.mk.injEq] using h

/-- Contribution of one block of `p` indices, added to the previous subtotal. -/
def checkBlock (k : ℕ) (Y : ℕ → ℤ) (D : Data) (lo hi : ℕ)
    (u v : ℕ → Ival) (d : ℕ) : Bool :=
  let a := min lo (d+1)
  let b := min hi (d+1)
  equal (v d) (addI (u d) (sumIval (b-a) fun j => item k Y D d (a+j)))

theorem accumulate {k lo hi : ℕ} {Y : ℕ → ℤ} {r s : ℕ → ℕ → ℤ} {D : Data}
    {u v : ℕ → Ival} (hk : k ≤ 250) (hy : Columns (k+1) Y) (ht : Prepared k r s D)
    (hl : lo ≤ hi) (hu : Prefix k r s lo u)
    (h : Done (checkBlock k Y D lo hi u v) (retained k)) : Prefix k r s hi v := by
  intro d hd
  have hc := h d hd
  unfold checkBlock at hc
  dsimp only at hc
  rw [equal_spec hc, hu d hd, item_eq hk hy ht d, ← sum_append, Nat.add_sub_of_le (by omega)]

def checkFinal (v expected : ℕ → Ival) (d : ℕ) : Bool := inside (v d) (expected d)

theorem finish {k : ℕ} {r s : ℕ → ℕ → ℤ} {v expected : ℕ → Ival}
    (h : Prefix k r s (retained k) v)
    (hc : Done (checkFinal v expected) (retained k)) : degreeOK k r s expected = true := by
  unfold degreeOK
  refine List.all_eq_true.mpr fun d hd => ?_
  have hd' : d < retained k := List.mem_range.mp hd
  have ht := hc d hd'
  rw [checkFinal, h d hd', Nat.min_eq_right (by omega : d+1 ≤ retained k)] at ht
  exact ht

end
end Haagerup.ChiPacked.Batch
