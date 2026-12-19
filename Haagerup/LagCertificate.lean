/-
Copyright (c) 2026 Alin Galatan. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alin Galatan
-/
module

public import Haagerup.LagSeries

@[expose] public section

/-!
# Certifying Laguerre midpoints one radial cell at a time

For fixed order `a` and cell `i` only the recurrences at the two adjacent boundaries
are needed. The checker follows them for the 251 degrees and compares with a single
packed vector of signed midpoint witnesses at scale 2^608. It validates the coarser scale
2^192 against the same witnesses, with Euclidean division for negative entries.
-/

set_option warningAsError true

namespace Haagerup.Lag

open HaagerupKernel.Cell

abbrev Interval := Int × Int

/-- Boundary recurrence at a single grid point. -/
def boundary (a n i : Nat) (prev cur : Interval) : Interval :=
  if i == 0 then (0, 0)
  else
    let numS : Int := Int.ofNat (9 * i * i) - Int.ofNat (1024 * (2 * n + 1 + a))
    let p1 := ivDivPosL (ivMulIntL cur numS) 1024
    let p2 := ivMulIntL prev (-(Int.ofNat (n + a)))
    ivDivPosL (ivAddL p1 p2) (Int.ofNat (n + 1))

/-- The current integral followed by the next `rem` degrees. -/
def stripeFrom (a i : Nat) : Nat → Nat → Interval → Interval → Interval → Interval →
    Interval → List Interval
  | 0, _, j, _, _, _, _ => [j]
  | rem + 1, n, j, prevL, curL, prevR, curR =>
    let t1 := ivMulIntL j (-(Int.ofNat (2 * n + a)))
    let t2 := ivMulIntL (ivSubL curR curL) (-2)
    let j' := ivDivPosL (ivAddL t1 t2) (Int.ofNat (2 * (n + 1)))
    j :: stripeFrom a i rem (n + 1) j'
      curL (boundary a n i prevL curL) curR (boundary a n (i + 1) prevR curR)

/-- All degrees of a single cell, in order from zero to 250. -/
def stripe (a i : Nat) : List Interval :=
  let l := initial a i
  let r := initial a (i + 1)
  stripeFrom a i 250 0 (ivSubL r.1 l.1) (0, 0) l.2 (0, 0) r.2

/-- The order-`n` midpoint in a little-endian vector of 1408-bit lanes. -/
def mid (w n : Nat) : Int :=
  Int.ofNat ((w >>> (1408 * n)) &&& ((1 <<< 1408) - 1)) - (2 : Int) ^ 676

/-- Check the width flags, both rounded values and the bound used for the dot products. -/
def entryOK (x : Interval) (m : Int) : Bool :=
  toMid x sh416 == (true, m) && toMid x sh832 == (true, m / sh416) &&
    decide (m.natAbs ≤ 2 ^ 676)

/-- Consume one midpoint per interval, requiring zero beyond the last lane. -/
def checkEntries : List Interval → Nat → Bool
  | [], w => w == 0
  | x :: xs, w => entryOK x (mid w 0) && checkEntries xs (w >>> 1408)

/-- Check a single packed column of 251 midpoints against the interval recurrences. -/
def stripeOK (a i : Nat) (w : Nat) : Bool :=
  checkEntries (stripe a i) w

private theorem getD_ofFn {α : Type} {n : Nat} (f : Fin n → α) (i : Nat) (d : α) (h : i < n) :
    (Array.ofFn f).getD i d = f ⟨i, h⟩ := by
  have he : i < (Array.ofFn f).size := by rw [Array.size_ofFn]; exact h
  simp only [Array.getD, he, ↓reduceDIte]
  exact Array.getElem_ofFn he

private theorem getD_push_lt {α : Type} (xs : Array α) (x d : α) {i : Nat} (h : i < xs.size) :
    (xs.push x).getD i d = xs.getD i d := by
  have he : i < (xs.push x).size := by rw [Array.size_push]; omega
  simp only [Array.getD, h, he, ↓reduceDIte]
  exact Array.getElem_push_lt h

private theorem getD_push_eq {α : Type} (xs : Array α) (x d : α) {i : Nat} (h : xs.size = i) :
    (xs.push x).getD i d = x := by
  subst i
  have he : xs.size < (xs.push x).size := by rw [Array.size_push]; omega
  simp only [Array.getD, he, ↓reduceDIte]
  exact Array.getElem_push_eq

private theorem lagPrefix (a rem n : Nat)
    (j bm b : Array Interval) (acc : Array (Array Interval)) {k : Nat} (hk : k < acc.size) :
    (lagRecLoop a rem n j bm b acc).getD k #[] = acc.getD k #[] := by
  induction rem generalizing n j bm b acc with
  | zero => rw [lagRecLoop]
  | succ rem ih =>
    rw [lagRecLoop, ih _ _ _ _ _ (by rw [Array.size_push]; omega), getD_push_lt _ _ _ hk]

private theorem stripeFrom_spec (a i : Nat) (hi : i < 64) (rem n : Nat)
    (j bm b : Array Interval) (acc : Array (Array Interval))
    (hsize : acc.size = n + 1) (hj : acc.getD n #[] = j) {p : Nat} (hp : p ≤ rem) :
    (stripeFrom a i rem n (j.getD i (0, 0)) (bm.getD i (0, 0)) (b.getD i (0, 0))
        (bm.getD (i + 1) (0, 0)) (b.getD (i + 1) (0, 0))).getD p (0, 0) =
      ((lagRecLoop a rem n j bm b acc).getD (n + p) #[]).getD i (0, 0) := by
  induction rem generalizing n j bm b acc p with
  | zero =>
    have : p = 0 := by omega
    subst p
    rw [stripeFrom, List.getD_cons_zero, lagRecLoop, Nat.add_zero, hj]
  | succ rem ih =>
    cases p with
    | zero =>
      rw [stripeFrom, List.getD_cons_zero, Nat.add_zero n,
        lagPrefix _ _ _ _ _ _ _ (by omega), hj]
    | succ p =>
      rw [stripeFrom, List.getD_cons_succ, lagRecLoop, show n + (p + 1) = n + 1 + p by omega,
        ← ih (n + 1) _ _ _ _ (by rw [Array.size_push]; omega) (getD_push_eq _ _ _ hsize) (by omega)]
      rw [getD_ofFn _ i (0, 0) hi, getD_ofFn _ i (0, 0) (by omega),
          getD_ofFn _ (i + 1) (0, 0) (by omega)]
      rfl

/-- Each vertical stripe agrees entry for entry with the corresponding column of the array computation. -/
theorem stripe_spec {a i n : Nat} (ha : a < 19) (hi : i < 64) (hn : n ≤ 250) :
    (stripe a i).getD n (0, 0) =
      (((lagTable1024.getD a #[]).getD n #[]).getD i (0, 0)) := by
  unfold lagTable1024
  rw [getD_ofFn _ a #[] ha]
  dsimp only
  have base (j bm b : Array Interval) := stripeFrom_spec a i hi 250 0 j bm b #[j] rfl rfl hn
  rw [← Nat.zero_add n, ← base]
  rw [getD_ofFn _ i (0, 0) hi, getD_ofFn _ i (0, 0) (by omega),
      getD_ofFn _ (i + 1) (0, 0) (by omega)]
  dsimp only
  rw [getD_ofFn _ (i + 1) _ (by omega), getD_ofFn _ i _ (by omega)]
  have hil : i < 65 := by omega
  have hir : i + 1 < 65 := by omega
  simp [stripe, Array.getD, hir, initial_eq _ _ hil, initial_eq _ _ hir]

private theorem stripeFrom_length (a i rem n : Nat) (j l₀ l r₀ r : Interval) :
    (stripeFrom a i rem n j l₀ l r₀ r).length = rem + 1 := by
  induction rem generalizing n j l₀ l r₀ r with
  | zero => rfl
  | succ rem ih => rw [stripeFrom, List.length_cons, ih]

theorem stripe_length (a i : Nat) : (stripe a i).length = 251 := by
  unfold stripe
  rw [stripeFrom_length]

private theorem mid_succ (w n : Nat) : mid w (n + 1) = mid (w >>> 1408) n := by
  unfold mid
  rw [Nat.mul_succ, Nat.add_comm _ 1408, Nat.shiftRight_add]

private theorem checkEntries_spec (xs : List Interval) (w : Nat) (hw : checkEntries xs w = true)
    (n : Nat) (hn : n < xs.length) :
    entryOK (xs.getD n (0, 0)) (mid w n) = true := by
  induction xs generalizing n w with
  | nil => simp at hn
  | cons x xs ih =>
    rw [checkEntries, Bool.and_eq_true] at hw
    cases n with
    | zero => exact hw.1
    | succ n =>
      rw [List.getD_cons_succ, mid_succ]
      exact ih _ hw.2 n (Nat.lt_of_succ_lt_succ hn)

private theorem checkEntries_size (xs : List Interval) (w : Nat) (hw : checkEntries xs w = true) :
    w >>> (1408 * xs.length) = 0 := by
  induction xs generalizing w with
  | nil =>
    rw [checkEntries, beq_iff_eq] at hw
    exact hw
  | cons x xs ih =>
    rw [checkEntries, Bool.and_eq_true] at hw
    rw [List.length_cons, Nat.mul_succ, Nat.add_comm _ 1408, Nat.shiftRight_add]
    exact ih _ hw.2

/-- All 251 lanes are checked, and no higher bit is set. -/
theorem stripeOK_size {a i w : Nat} (hw : stripeOK a i w = true) : w < 1 <<< (1408 * 251) := by
  have shift (x k : Nat) : x >>> k = 0 → x < 1 <<< k := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.one_mul]
    exact (Nat.div_eq_zero_iff_lt (Nat.pow_pos (by decide : 0 < 2))).mp
  have hz := checkEntries_size (stripe a i) w hw
  rw [stripe_length] at hz
  exact shift w (1408 * 251) hz

/-- The two midpoint reductions used by the cell maps, with their respective success flags.
The last bound ensures the signed 608-bit midpoint fits the biased lane. -/
theorem stripeOK_spec {a i n w : Nat} (ha : a < 19) (hi : i < 64) (hn : n ≤ 250)
    (hw : stripeOK a i w = true) :
    let x := (((lagTable1024.getD a #[]).getD n #[]).getD i (0, 0))
    toMid x sh416 = (true, mid w n) ∧
    toMid x sh832 = (true, mid w n / sh416) ∧
    (mid w n).natAbs ≤ 2 ^ 676 := by
  have h := checkEntries_spec (stripe a i) w hw n (by rw [stripe_length]; omega)
  rw [stripe_spec ha hi hn, entryOK, Bool.and_eq_true, Bool.and_eq_true,
      beq_iff_eq, beq_iff_eq, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- Bounds for the coarser packing, including negative entries rounded down. -/
theorem coarse_bound {m : Int} (h : m.natAbs ≤ 2 ^ 676) :
    (m / sh416).natAbs ≤ 2 ^ 260 := by
  have hd : 0 < sh416 := by decide +kernel
  have hmul : (2 : Int) ^ 260 * sh416 = 2 ^ 676 := by decide +kernel
  have lo : -(2 : Int) ^ 260 ≤ m / sh416 := by
    rw [Int.le_ediv_iff_mul_le hd, Int.neg_mul, hmul]
    omega
  have hi : m / sh416 ≤ (2 : Int) ^ 260 := by
    apply Int.ediv_le_of_le_mul hd
    rw [hmul]
    omega
  omega

/-- The midpoint table internal to `modeOverlapsAt`, before either contraction. -/
def mAndOk (shLag : Int) : Array (Array (Bool × Array Int × Int)) :=
  Array.ofFn fun (aIdx : Fin 19) =>
    let ta := lagTable1024.getD aIdx.val #[]
    Array.ofFn fun (nIdx : Fin 251) =>
      let row := ta.getD nIdx.val #[]
      let mRow : Array (Bool × Int) := Array.ofFn fun (iIdx : Fin 64) =>
        toMid (row.getD iIdx.val (0, 0)) shLag
      let okRow := (List.range 64).all fun i => (mRow.getD i (false, 0)).1
      let ints := Array.ofFn fun (iIdx : Fin 64) => (mRow.getD iIdx.val (false, 0)).2
      let sAbs := sumInt 64 fun i => Int.ofNat (ints.getD i 0).natAbs
      (okRow, ints, sAbs)

/-- Assemble the 64 midpoint lanes for one degree and take their absolute sum. -/
def checkedRow (m : Nat → Int) : Bool × Array Int × Int :=
  let v := Array.ofFn fun i : Fin 64 => m i.val
  (true, v, sumInt 64 fun i => Int.ofNat (v.getD i 0).natAbs)

private theorem checkedRow_eq {a n : Nat} (ha : a < 19) (hn : n ≤ 250)
    (sh : Int) (m : Nat → Int)
    (h : ∀ i < 64, toMid (((lagTable1024.getD a #[]).getD n #[]).getD i (0, 0)) sh = (true, m i)) :
    ((mAndOk sh).getD a #[]).getD n (false, #[], 0) = checkedRow m := by
  unfold mAndOk
  rw [getD_ofFn _ a #[] ha, getD_ofFn _ n (false, #[], 0) (by omega)]
  dsimp only
  let row := (lagTable1024.getD a #[]).getD n #[]
  let mr := Array.ofFn fun i : Fin 64 => toMid (row.getD i.val (0, 0)) sh
  have he (i : Nat) (hi : i < 64) : mr.getD i (false, 0) = (true, m i) := by
    unfold mr
    rw [getD_ofFn _ i _ hi]
    exact h i hi
  have hok : (List.range 64).all (fun i => (mr.getD i (false, 0)).1) = true := by
    apply List.all_eq_true.mpr
    intro i hi
    rw [he i (List.mem_range.mp hi)]
  have ints : (fun i : Fin 64 => (mr.getD i.val (false, 0)).2) = (fun i => m i.val) := by
    funext i
    rw [he i.val i.isLt]
  unfold mr row at hok ints
  rw [hok, ints]
  rfl

/-- The success flags, the midpoint rows and the absolute sums for both scales. -/
theorem mAndOk_spec {a n : Nat} (ha : a < 19) (hn : n ≤ 250)
    (w : Nat → Nat) (hw : ∀ i < 64, stripeOK a i (w i) = true) :
    ((mAndOk sh416).getD a #[]).getD n (false, #[], 0) = checkedRow (fun i => mid (w i) n) ∧
    ((mAndOk sh832).getD a #[]).getD n (false, #[], 0) = checkedRow (fun i => mid (w i) n / sh416) :=
  ⟨checkedRow_eq ha hn _ _ fun i hi => (stripeOK_spec ha hi hn (hw i hi)).1,
   checkedRow_eq ha hn _ _ fun i hi => (stripeOK_spec ha hi hn (hw i hi)).2.1⟩

/-- Both reductions of the entire table succeed whenever the stripes are certified. -/
theorem mode_widthOK (w : Nat → Nat → Nat) (hw : ∀ a < 19, ∀ i < 64, stripeOK a i (w a i) = true)
    (cre cim : Array Int) :
    (modeOverlapsAt sh416 sh680 cre cim lagTable1024).1 = true ∧
    (modeOverlapsAt sh832 sh216 cre cim lagTable1024).1 = true := by
  let ok (sh : Int) := (List.range 19).all fun a =>
    (List.range 251).all fun n => (((mAndOk sh).getD a #[]).getD n (false, #[], 0)).1
  unfold modeOverlapsAt
  dsimp only
  change ok sh416 = true ∧ ok sh832 = true
  simp only [ok, List.all_eq_true, List.mem_range]
  constructor
  · intro a ha n hn
    rw [(mAndOk_spec ha (by omega : n ≤ 250) (w a) (hw a ha)).1]
    rfl
  · intro a ha n hn
    rw [(mAndOk_spec ha (by omega : n ≤ 250) (w a) (hw a ha)).2]
    rfl

end Haagerup.Lag
