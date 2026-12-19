/-
Copyright (c) 2026 Alin Galatan. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alin Galatan
-/
module

public import Haagerup.TigerFast
public meta import Haagerup.TigerFast
public import Haagerup.TigerFinal
public meta import Haagerup.TigerFinal
public import Haagerup.Data.TigerData
public meta import Haagerup.Data.TigerData
public import Haagerup.LagWords.Build
public meta import Haagerup.LagWords.Build
public meta import Lean.Elab.Term

@[expose] public section

/-!
# Candidate subtotals for the reflected pair

The elaborator computes each first product and right column just once. It
generates pairs of literal natural numbers. The kernel checks each subtotal
independently, and also checks the sum against the original list of intervals.
-/
set_option warningAsError true

namespace Haagerup.TigerWitness
open HaagerupKernel.Cell Haagerup.Data Haagerup.TigerFast Haagerup.ModePacking

private meta def fields (a : ℕ) : Array (Array ℤ) := Id.run do
  let mut result := #[]
  for i in [:64] do
    let row := (Lag.stripe a i).map (fun x => (toMid x sh832).2)
    result := result.push row.toArray
  return result

private meta def sums (A : Array (Array ℤ)) : Array ℤ :=
  Array.ofFn fun n : Fin 251 => sumInt 64 fun i => Int.ofNat A[i]![n.val]!.natAbs

private meta def columns (A B : Array (Array ℤ)) (C : Matrix) : Array ℕ := Id.run do
  let p := Array.ofFn fun i : Fin 64 =>
    PackedDot.pack 576 251 (fun n => A[i.val]![n]!)
  let g := Array.ofFn fun j : Fin 64 => sumInt 64 (fun i => p[i]! * C i j.val)
  let bias := (((1 <<< (576 * 251)) - 1) / ((1 <<< 576) - 1) : ℕ) <<< 575
  return Array.ofFn fun y : Fin 251 =>
    ((sumInt 64 fun j => g[j]! * B[j]![y.val]!) + Int.ofNat bias).toNat

private meta def witness (m : ℕ) : ℕ × ℕ := Id.run do
  let a := (m - 17) + (17 - m)
  let b := (m - 18) + (18 - m)
  let k₀ := (a + b - 1) / 2
  let A := fields a
  let B := fields b
  let u := sums A
  let v := sums B
  let cr := fun i j => getCoeff tigCreArr m (64*i+j)
  let ci := fun i j => getCoeff tigCimArr m (64*i+j)
  let r := columns A B cr
  let s := columns A B ci
  let sr := stats cr
  let si := stats ci
  let mut lo := 0
  let mut hi := 0
  for k in [k₀:251] do
    let mut l := 0
    let mut h := 0
    for x in [:k-k₀+1] do
      let y := k-k₀-x
      let pair := TigerNat.contribution m x y (digit r[y]! x) (digit s[y]! x)
        (radius sr u[x]! v[y]!) (radius si u[x]! v[y]!)
      l := l + pair.1
      h := h + pair.2
    lo := lo + (l <<< (832*k))
    hi := hi + (h <<< (832*k))
  return (lo, hi)

/-- A pair of unsigned subtotal streams, from lowest to highest degree. -/
elab "tigerRow " m:num : term => do
  let (l, h) := witness m.getNat
  return Lean.mkApp4 (Lean.mkConst ``Prod.mk [.zero,.zero]) (Lean.mkConst ``Nat)
    (Lean.mkConst ``Nat) (Lean.mkRawNatLit l) (Lean.mkRawNatLit h)

/-- Test the two lanes for each degree in the half-open interval [start,start+n). -/
def batch (f : ℕ → ℕ × ℕ) (p : ℕ × ℕ) (start : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 =>
    let k := start + n
    let w := f k
    (w.1 == TigerFinal.digit p.1 k && w.2 == TigerFinal.digit p.2 k) && batch f p start n

theorem batch_spec {f : ℕ → ℕ × ℕ} {p : ℕ × ℕ} {start n : ℕ} (h : batch f p start n = true) :
    ∀ k, start ≤ k → k < start + n → f k = (TigerFinal.digit p.1 k, TigerFinal.digit p.2 k) := by
  induction n with
  | zero => intro k _ _; omega
  | succ n ih =>
    simp only [batch, Bool.and_eq_true, beq_iff_eq] at h
    intro k hl hu
    by_cases he : k = start + n
    · subst k
      exact Prod.ext h.1.1 h.1.2
    · exact ih h.2 k hl (by omega)

/-- Data used by several diagonal checks. No value is trusted. -/
structure Cache where
  r : ℕ → ℕ
  i : ℕ → ℕ
  u : ℕ → ℕ
  v : ℕ → ℕ
  sr : ℕ × ℕ
  si : ℕ × ℕ
  p : ℕ → ℕ

def node (cut : ℕ) (l r : ℕ → ℕ) (i : ℕ) : ℕ :=
  if Nat.ble cut i then r i else l i

private meta def tree (xs : Array ℕ) : ℕ → ℕ → Lean.Expr
  | 0, i => Lean.mkLambda `i .default (Lean.mkConst ``Nat) (Lean.mkRawNatLit (xs[i]?.getD 0))
  | d + 1, i =>
    let cut := i + 2 ^ d
    Lean.mkApp3 (Lean.mkConst ``node) (Lean.mkRawNatLit cut) (tree xs d i) (tree xs d cut)

private meta def pairExpr (r : ℤ × ℤ) : Lean.Expr :=
  Lean.mkApp4 (Lean.mkConst ``Prod.mk [.zero,.zero]) (Lean.mkConst ``Nat)
    (Lean.mkConst ``Nat) (Lean.mkRawNatLit r.1.toNat) (Lean.mkRawNatLit r.2.toNat)

elab "tigerCache " m:num : term => do
  let m := m.getNat
  let A := fields ((m - 17) + (17 - m))
  let B := fields ((m - 18) + (18 - m))
  let cr := fun i j => getCoeff tigCreArr m (64*i+j)
  let ci := fun i j => getCoeff tigCimArr m (64*i+j)
  let p := A.map fun row =>
    ((PackedDot.pack 576 251 fun n => row[n]!) + Int.ofNat TigerFast.bias).toNat
  return Lean.mkApp7 (Lean.mkConst ``Cache.mk)
    (tree (columns A B cr) 8 0) (tree (columns A B ci) 8 0)
    (tree ((sums A).map Int.toNat) 8 0) (tree ((sums B).map Int.toNat) 8 0)
    (pairExpr (stats cr)) (pairExpr (stats ci)) (tree p 6 0)

def cachedTerm (m : ℕ) (c : Cache) (x y : ℕ) : ℕ × ℕ :=
  let d := 64 * c.u x + 64 * c.v y
  TigerNat.contribution m x y (digit (c.r y) x) (digit (c.i y) x)
    (c.sr.2 * d + c.sr.1) (c.si.2 * d + c.si.1)

def cached (m : ℕ) (c : Cache) (k : ℕ) : ℕ × ℕ :=
  let a := (m - 17) + (17 - m)
  let b := (m - 18) + (18 - m)
  let k₀ := (a + b - 1) / 2
  if k < k₀ then (0, 0)
  else diagonal (fun x => forceIndex (k - k₀ - x) (cachedTerm m c x)) (k - k₀ + 1)

def asInts (s : ℕ × ℕ) : ℤ × ℤ := (Int.ofNat s.1, Int.ofNat s.2)

/-- Check the sum and maximum of absolute values of each coefficient matrix. -/
def cacheStats (Cr Ci : Matrix) (c : Cache) : Bool :=
  stats Cr == asInts c.sr && stats Ci == asInts c.si

-- The first 64 entries also check the repacked left operand. Its columns
-- are shared by every subsequent multiplication.
def input (c : Cache) (i : ℕ) : ℤ :=
  Int.ofNat (c.p i) - Int.ofNat TigerFast.bias

def product (W : Words) (C : Matrix) (b : ℕ) (c : Cache) (k : ℕ) : ℕ :=
  let p := sumInt 64 fun j =>
    (sumInt 64 fun i => input c i * C i j) * coarseMid (W b j) k
  (p + Int.ofNat TigerFast.bias).toNat

/-- Two packed product columns and both absolute sums for one radial degree. -/
def cacheSlot (W : Words) (Cr Ci : Matrix) (m : ℕ) (c : Cache) (k : ℕ) : Bool :=
  let a := (m - 17) + (17 - m)
  let b := (m - 18) + (18 - m)
  c.r k == product W Cr b c k && c.i k == product W Ci b c k &&
    fastLagSum W a k == Int.ofNat (c.u k) && fastLagSum W b k == Int.ofNat (c.v k) &&
    (if k < 64 then input c k == cw (W a k) else true)

/-- Check consecutive radial degrees, sharing the matrix products within the batch. -/
def cacheBatch (W : Words) (Cr Ci : Matrix) (m : ℕ) (c : Cache) (start : ℕ) : ℕ → Bool
  | 0 => true
  | t + 1 => cacheSlot W Cr Ci m c (start + t) && cacheBatch W Cr Ci m c start t

/-- The coefficient statistics and all cache entries through degree `n - 1` are checked. -/
def CacheVerified (W : Words) (Cr Ci : Matrix) (m : ℕ) (c : Cache) (n : ℕ) : Prop :=
  cacheStats Cr Ci c = true ∧ ∀ k < n, cacheSlot W Cr Ci m c k = true

theorem cacheStart (W : Words) (Cr Ci : Matrix) (m : ℕ) (c : Cache)
    (test : cacheStats Cr Ci c = true) : CacheVerified W Cr Ci m c 0 :=
  ⟨test, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩

theorem cacheExtend {W : Words} {Cr Ci : Matrix} {m : ℕ} {c : Cache} {n t : ℕ}
    (prev : CacheVerified W Cr Ci m c n) (test : cacheBatch W Cr Ci m c n t = true) :
    CacheVerified W Cr Ci m c (n + t) := by
  induction t with
  | zero => exact prev
  | succ t ih =>
    rw [cacheBatch, Bool.and_eq_true] at test
    refine ⟨prev.1, fun k hk => ?_⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl | hl
    · exact test.1
    · exact (ih test.2).2 k hl

private theorem radius_eq (s : ℕ × ℕ) (u v : ℕ) :
    radius (asInts s) (Int.ofNat u) (Int.ofNat v) = s.2 * (64 * u + 64 * v) + s.1 := by
  apply Eq.trans _ (Int.toNat_natCast (s.2 * (64 * u + 64 * v) + s.1))
  simp only [radius, asInts, Int.ofNat_eq_natCast, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]

private theorem sum_congr {f g : ℕ → ℤ} {n : ℕ} (h : ∀ i < n, f i = g i) :
    sumInt n f = sumInt n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumInt, sumInt, h n (by omega), ih (fun i hi => h i (by omega))]

private theorem product_eq {W : Words} {Cr Ci : Matrix} {m : ℕ} {c : Cache}
    (ok : CacheVerified W Cr Ci m c 251) (C : Matrix) (b k : ℕ) :
    product W C b c k = column W C ((m - 17) + (17 - m)) b k := by
  let a := (m - 17) + (17 - m)
  have he (i : ℕ) (hi : i < 64) : input c i = cw (W a i) := by
    have h := ok.2 i (by omega)
    simp only [cacheSlot, Bool.and_eq_true, hi, ↓reduceIte, beq_iff_eq] at h
    exact h.2
  have hl (j : ℕ) : (sumInt 64 fun i => input c i * C i j) = left W C a j :=
    sum_congr fun i hi => by rw [he i hi]
  unfold product
  simp only [hl]
  rfl

theorem cachedTerm_eq {W : Words} {Cr Ci : Matrix} {m : ℕ} {c : Cache}
    (ok : CacheVerified W Cr Ci m c 251) {x y : ℕ} (hx : x < 251) (hy : y < 251) :
    cachedTerm m c x y = TigerFast.term W Cr Ci m x y := by
  have hs := ok.1
  have hu := ok.2 x hx
  have hv := ok.2 y hy
  simp only [cacheStats, Bool.and_eq_true, beq_iff_eq] at hs
  simp only [cacheSlot, Bool.and_eq_true, beq_iff_eq] at hu hv
  simp only [cachedTerm, TigerFast.term, hv.1.1.1.1, hv.1.1.1.2, product_eq ok,
    hu.1.1.2, hv.1.2, hs.1, hs.2, radius_eq]

private theorem diagonal_congr {f g : ℕ → ℕ × ℕ} {n : ℕ}
    (h : ∀ i < n, f i = g i) : diagonal f n = diagonal g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [diagonal, diagonal, h n (by omega), ih (fun i hi => h i (by omega))]

/-- Cached evaluation agrees with the original subtotal throughout the certified range. -/
theorem cached_eq {W : Words} {Cr Ci : Matrix} {m : ℕ} {c : Cache}
    (ok : CacheVerified W Cr Ci m c 251) (k : ℕ) (hk : k < 251) :
    cached m c k = unsigned W Cr Ci m k := by
  simp only [cached, unsigned]
  split
  · rfl
  refine diagonal_congr fun x hx => ?_
  have force (f : ℕ → ℕ × ℕ) (i : ℕ) : forceIndex i f = f i := rfl
  rw [force, force]
  exact cachedTerm_eq ok (by omega) (by omega)

end Haagerup.TigerWitness
