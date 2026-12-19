/-
Copyright (c) 2026 Alin Galatan. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alin Galatan
-/
module

public import HaagerupKernel.Basic

@[expose] public section

/-!
# Cell maps, Laguerre integrals and reflected overlaps

The four arrays of a map contain its real and imaginary parts and a
sum-of-squares witness. Each array has 36 slices of 64 × 64 signed integers.
The coefficient of mode ℓ and cell (i,j) is at position 4096 ℓ + 64 i + j.

* `CellPacking.total_eq` identifies the packed check with `sosCellTot`.
  The bound on the cell map follows from `norm_cellFn_le`.
* `lagTable1024` encloses the Laguerre integrals of Appendix A.2.
  `modeOverlapsAt` combines their midpoints with certified error bounds.
* `mem_muTigOf` turns `tigMuCheck` into the reflected overlap enclosures.
  The smoothed energies use the same integrals at higher precision.
  The certificate uses `Haagerup.ChiPacked.table_sound`, proved by
  a change of basis and a bound on the missing energy.

-/

set_option warningAsError true

namespace HaagerupKernel.Cell

/-- Read entry `(k, cell)` (`k < 36`, `cell = 64 * i + j < 4096`). -/
@[inline] def getCoeff (arr : Array Int) (k cell : Nat) : Int :=
  arr.getD (k * 4096 + cell) 0

/-- Structural sum `∑_{k=0}^{n-1} f k` for transparent induction proofs. -/
def sumInt : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumInt n f + f n

/-- Max `|f k|` over `k < n`. -/
def maxAbsInt : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => max (maxAbsInt n f) (Int.ofNat (f n).natAbs)

/-! ### 1. The sum-of-squares check of Lemma 4.3 (exact integers, tables at scale `2⁻²⁴`, bound `2⁴⁸`) -/

/-- The bound `2⁴⁸` of the sum-of-squares inequality (4.3): the tables are at scale `2⁻²⁴`. -/
def sosCap : Int := (2 : Int) ^ 48

/-- The left-hand side of the inequality (4.3) of Lemma 4.3 for one cell: with `c_ℓ` the entries of the cell table
`(creArr, cimArr)` and `s_ℓ` those of the witness table `(qreArr, qimArr)` in this cell, and
`κ_m = ∑_d (c_{d+m} conj c_d + s_{d+m} conj s_d)`, the integer `κ₀ + 2 ∑_{m=1}^{35} (|Re κ_m| + |Im κ_m|)`. -/
def sosCellTot (creArr cimArr qreArr qimArr : Array Int) (cell : Nat) : Int :=
  let cr := fun k => getCoeff creArr k cell
  let ci := fun k => getCoeff cimArr k cell
  let qr := fun k => getCoeff qreArr k cell
  let qi := fun k => getCoeff qimArr k cell
  let e0 := sumInt 36 fun k =>
    cr k * cr k + ci k * ci k + qr k * qr k + qi k * qi k
  let tail := sumInt 35 fun m0 =>
    let m := m0 + 1
    let re_m := sumInt (36 - m) fun d =>
      cr (d + m) * cr d + ci (d + m) * ci d + qr (d + m) * qr d + qi (d + m) * qi d
    let im_m := sumInt (36 - m) fun d =>
      ci (d + m) * cr d - cr (d + m) * ci d + qi (d + m) * qr d - qr (d + m) * qi d
    2 * (Int.ofNat re_m.natAbs + Int.ofNat im_m.natAbs)
  e0 + tail

/-- The sum-of-squares check (Computation 1): the inequality (4.3) holds in each of the `4096` cells. By Lemma 4.3
the cell map of `(creArr, cimArr)` then takes values in the closed unit disk (`norm_cellFn_le`). -/
def sosAllOK (creArr cimArr qreArr qimArr : Array Int) : Bool :=
  (List.range 4096).all fun cell =>
    decide (sosCellTot creArr cimArr qreArr qimArr cell ≤ sosCap)

/-! ### 2. 1024-bit integer-interval Laguerre cell integrals (`s_i = 9 i² / 1024`) -/

/-- The scale `2¹⁰²⁴` of the interval arithmetic of this file: a pair `(lo, hi)` of integers encloses the real
number `x` if `lo ≤ 2¹⁰²⁴ x ≤ hi` (Appendix A.1). -/
def dLag : Int := (2 : Int) ^ 1024

/-- Sum of two enclosures. -/
@[inline] def ivAddL (a b : Int × Int) : Int × Int := (a.1 + b.1, a.2 + b.2)
/-- Difference of two enclosures. -/
@[inline] def ivSubL (a b : Int × Int) : Int × Int := (a.1 - b.2, a.2 - b.1)
/-- Product of an enclosure with an integer. -/
@[inline] def ivMulIntL (a : Int × Int) (c : Int) : Int × Int :=
  if 0 ≤ c then (a.1 * c, a.2 * c) else (a.2 * c, a.1 * c)
/-- Quotient of an enclosure by a positive integer, the lower endpoint rounded down and the upper one rounded up. -/
@[inline] def ivDivPosL (a : Int × Int) (d : Int) : Int × Int :=
  (a.1 / d, -((-a.2) / d))

/-- Shift interval `iv` down by `sh > 0` and extract `(width ≤ 2, midpoint)`. -/
@[inline] def toMid (iv : Int × Int) (sh : Int) : Bool × Int :=
  let bp := ivDivPosL iv sh
  (decide (bp.2 - bp.1 ≤ 2), (bp.1 + bp.2) / 2)

/-- Taylor loop `k = 1 .. mMax` accumulating `∑_{k=0}^{mMax} s^k / k!` at scale `dLag`. -/
def expPosLoop (sNum : Int) : Nat → Nat → (Int × Int) → (Int × Int) → (Int × Int) × (Int × Int)
  | 0, _, term, acc => (term, acc)
  | rem + 1, k, term, acc =>
    let den := Int.ofNat (1024 * k)
    let term' := ivDivPosL (term.1 * sNum, term.2 * sNum) den
    expPosLoop sNum rem (k + 1) term' (ivAddL acc term')

/-- Rigorous 1024-bit interval enclosure of `exp(-9 i² / 1024)` for `i ≤ 64`. -/
def expNegS (i : Nat) : Int × Int :=
  if i == 0 then (dLag, dLag)
  else
    let sNum := Int.ofNat (9 * i * i)
    let (termLast, acc) := expPosLoop sNum 480 1 (dLag, dLag) (dLag, dLag)
    let remHi := 2 * (-((-termLast.2 * sNum) / Int.ofNat (1024 * 481)))
    let accHi := acc.2 + remHi
    ((dLag * dLag) / accHi, -((-(dLag * dLag)) / acc.1))

/-- The enclosures `expNegS i` of `exp (-s_i)` for `i ≤ 64`. -/
def expNegSArr : Array (Int × Int) :=
  Array.ofFn fun (i : Fin 65) => expNegS i.val

/-- Lower incomplete gamma series loop `k = 1 .. 480` for `(F0[i], bdy0[i])`. -/
def gamSeriesLoop (sNum9 : Int) (a : Nat) :
    Nat → Nat → (Int × Int) → (Int × Int) → (Int × Int) × (Int × Int)
  | 0, _, t, s => (t, s)
  | rem + 1, k, t, s =>
    let den := Int.ofNat (512 * (a + 2 + 2 * k))
    let t' := ivDivPosL (t.1 * sNum9, t.2 * sNum9) den
    gamSeriesLoop sNum9 a rem (k + 1) t' (ivAddL s t')

/-- Compute `(F0[i], bdy0[i])` at `s_i = 9 i² / 1024`, `r_i = 3 i / 32`. -/
def f0AndBdy0 (expArr : Array (Int × Int)) (a i : Nat) : (Int × Int) × (Int × Int) :=
  if i == 0 then ((0, 0), (0, 0))
  else
    let rPowNum := Int.ofNat ((3 * i) ^ (a + 2))
    let rPowDen := (2 : Int) ^ (5 * (a + 2))
    let e := expArr.getD i (0, 0)
    let pref := ivDivPosL (e.1 * rPowNum, e.2 * rPowNum) rPowDen
    let t0 := ivDivPosL (pref.1 * 2, pref.2 * 2) (Int.ofNat (a + 2))
    let sNum9 := Int.ofNat (9 * i * i)
    let (tLast, sAcc) := gamSeriesLoop sNum9 a 480 1 t0 t0
    let rem := 2 * (-((-tLast.2 * sNum9) / Int.ofNat (512 * (a + 2 + 2 * 481))))
    ((sAcc.1, sAcc.2 + rem), pref)

/-- Step `n → n + 1` of the Laguerre cell integral and boundary recurrences (`n = 0 .. nMax - 1`). -/
def lagRecLoop (a : Nat) :
    Nat → Nat → Array (Int × Int) → Array (Int × Int) → Array (Int × Int) →
    Array (Array (Int × Int)) → Array (Array (Int × Int))
  | 0, _, _, _, _, acc => acc
  | rem + 1, n, jc, bdym1, bdy0, acc =>
    let jn : Array (Int × Int) := Array.ofFn fun (idx : Fin 64) =>
      let i := idx.val
      let t1 := ivMulIntL (jc.getD i (0, 0)) (-(Int.ofNat (2 * n + a)))
      let t2 := ivMulIntL (ivSubL (bdy0.getD (i + 1) (0, 0)) (bdy0.getD i (0, 0))) (-2)
      ivDivPosL (ivAddL t1 t2) (Int.ofNat (2 * (n + 1)))
    let bdyNext : Array (Int × Int) := Array.ofFn fun (idx : Fin 65) =>
      let i := idx.val
      if i == 0 then (0, 0)
      else
        let numS : Int := Int.ofNat (9 * i * i) - Int.ofNat (1024 * (2 * n + 1 + a))
        let p1 := ivDivPosL (ivMulIntL (bdy0.getD i (0, 0)) numS) 1024
        let p2 := ivMulIntL (bdym1.getD i (0, 0)) (-(Int.ofNat (n + a)))
        ivDivPosL (ivAddL p1 p2) (Int.ofNat (n + 1))
    lagRecLoop a rem (n + 1) jn bdy0 bdyNext (acc.push jn)

/-- Full 1024-bit Laguerre cell table `I_tilde[a][n][i]` for `a ∈ 0..18`, `n ∈ 0..250`, `i ∈ 0..63`. -/
def lagTable1024 : Array (Array (Array (Int × Int))) :=
  let expArr := expNegSArr
  Array.ofFn fun (aIdx : Fin 19) =>
    let a := aIdx.val
    let fb := Array.ofFn fun (iIdx : Fin 65) => f0AndBdy0 expArr a iIdx.val
    let j0 := Array.ofFn fun (iIdx : Fin 64) =>
      ivSubL (fb.getD (iIdx.val + 1) ((0, 0), (0, 0))).1 (fb.getD iIdx.val ((0, 0), (0, 0))).1
    let bdy0 := Array.ofFn fun (iIdx : Fin 65) => (fb.getD iIdx.val ((0, 0), (0, 0))).2
    let bdym1 := Array.replicate 65 (0, 0)
    lagRecLoop a 250 0 j0 bdym1 bdy0 #[j0]

/-! ### 3. Rising factorials and the shared evaluator `modeOverlapsAt` -/

/-- Rising factorial `∏_{r=1}^a (n + r) = (n + a)! / n!`. -/
def risingFact (n : Nat) : Nat → Nat
  | 0 => 1
  | r + 1 => risingFact n r * (n + r + 1)

/-- Square an integer interval `[lo, hi]`. -/
@[inline] def sqIntIval (lo hi : Int) : Int × Int :=
  let sLo := if 0 ≤ lo then lo * lo else if hi ≤ 0 then hi * hi else 0
  let sHi := max (lo * lo) (hi * hi)
  (sLo, sHi)

/-- Structural interval sum `∑_{k=0}^{n-1} f k`. -/
def sumIval : Nat → (Nat → Ival) → Ival
  | 0, _ => zeroI
  | n + 1, f => addI (sumIval n f) (f n)

/-- Shared midpoint-radius evaluator for `modeOverlap(idxM, n1, n2)`:
divides `lagTable1024` by `shLag` and divides the `(creArr, cimArr)` bilinear product by `shDot`. -/
def modeOverlapsAt (shLag shDot : Int) (creArr cimArr : Array Int)
    (tbl : Array (Array (Array (Int × Int)))) :
    Bool × Array (Array (Array ((Int × Int) × (Int × Int)))) :=
  let mAndOk : Array (Array (Bool × Array Int × Int)) :=
    Array.ofFn fun (aIdx : Fin 19) =>
      let ta := tbl.getD aIdx.val #[]
      Array.ofFn fun (nIdx : Fin 251) =>
        let row := ta.getD nIdx.val #[]
        let mRow : Array (Bool × Int) := Array.ofFn fun (iIdx : Fin 64) =>
          toMid (row.getD iIdx.val (0, 0)) shLag
        let okRow := (List.range 64).all fun i => (mRow.getD i (false, 0)).1
        let ints := Array.ofFn fun (iIdx : Fin 64) => (mRow.getD iIdx.val (false, 0)).2
        let sAbs := sumInt 64 fun i => Int.ofNat (ints.getD i 0).natAbs
        (okRow, ints, sAbs)
  let widthOK := (List.range 19).all fun a =>
    (List.range 251).all fun n => ((mAndOk.getD a #[]).getD n (false, #[], 0)).1
  let out : Array (Array (Array ((Int × Int) × (Int × Int)))) :=
    Array.ofFn fun (mIdx : Fin 36) =>
      let idxM := mIdx.val
      let mSigned : Int := Int.ofNat idxM - 17
      let a := mSigned.natAbs
      let b := (1 - mSigned).natAbs
      let k0 := (a + b - 1) / 2
      let nr := 250 - k0
      let maRows := mAndOk.getD a #[]
      let mbRows := mAndOk.getD b #[]
      let gRe : Array (Array Int) := Array.ofFn fun (n1Idx : Fin (nr + 1)) =>
        let ma := (maRows.getD n1Idx.val (false, #[], 0)).2.1
        Array.ofFn fun (jIdx : Fin 64) =>
          let j := jIdx.val
          sumInt 64 fun i => ma.getD i 0 * getCoeff creArr idxM (64 * i + j)
      let gIm : Array (Array Int) := Array.ofFn fun (n1Idx : Fin (nr + 1)) =>
        let ma := (maRows.getD n1Idx.val (false, #[], 0)).2.1
        Array.ofFn fun (jIdx : Fin 64) =>
          let j := jIdx.val
          sumInt 64 fun i => ma.getD i 0 * getCoeff cimArr idxM (64 * i + j)
      let sumCre := sumInt 4096 fun cell => Int.ofNat (getCoeff creArr idxM cell).natAbs
      let sumCim := sumInt 4096 fun cell => Int.ofNat (getCoeff cimArr idxM cell).natAbs
      let maxCre := maxAbsInt 4096 fun cell => getCoeff creArr idxM cell
      let maxCim := maxAbsInt 4096 fun cell => getCoeff cimArr idxM cell
      Array.ofFn fun (n1Idx : Fin (nr + 1)) =>
        let n1 := n1Idx.val
        let sma := (maRows.getD n1 (false, #[], 0)).2.2
        let grRow := gRe.getD n1 #[]
        let giRow := gIm.getD n1 #[]
        Array.ofFn fun (n2Idx : Fin (nr + 1 - n1)) =>
          let n2 := n2Idx.val
          let smb := (mbRows.getD n2 (false, #[], 0)).2.2
          let mb := (mbRows.getD n2 (false, #[], 0)).2.1
          let pre := sumInt 64 fun j => grRow.getD j 0 * mb.getD j 0
          let pim := sumInt 64 fun j => giRow.getD j 0 * mb.getD j 0
          let errRe := maxCre * (64 * sma + 64 * smb) + sumCre
          let errIm := maxCim * (64 * sma + 64 * smb) + sumCim
          (ivDivPosL (pre - errRe, pre + errRe) shDot,
           ivDivPosL (pim - errIm, pim + errIm) shDot)
  (widthOK, out)

/-! ### 4. The overlaps of the reflected pair: `computeTigMu` and `tigMuCheck` (Appendix A.3) -/

/-- `2⁸³²`: reduces the Laguerre integrals from scale `2⁻¹⁰²⁴` to midpoints at scale `2⁻¹⁹²` (Appendix A.3, step 1). -/
def sh832 : Int := (2 : Int) ^ 832
/-- `2²¹⁶`: reduces the sums of products from scale `2⁻³⁸⁴` to scale `2⁻¹⁶⁸` (Appendix A.3, step 3). -/
def sh216 : Int := (2 : Int) ^ 216
/-- `2²⁵⁶`: reduces the squared moduli from scale `2⁻³³⁶` to `2⁻⁴⁸` times scale `2⁻¹²⁸` (Appendix A.3, step 4). -/
def sh256 : Int := (2 : Int) ^ 256

/-- The algorithm of Appendix A.3 for the cell table `(creArr, cimArr)`. The result is `(ok, μ)`: `μ` is the list of
`251` intervals at scale `2⁻¹²⁸` computed for the overlaps `μ₀, …, μ₂₅₀` (the sum (4.6) over the modes `m` and the
indices `n₁ + n₂ = n − k₀(m)`, with the signs `(-1)^m`), and `ok` says that every reduction to a midpoint succeeded.
If `ok = true`, the `n`-th interval contains `μ_n` (`mem_muTigOf` in `Haagerup/CellOverlapCore.lean`). -/
def computeTigMu (creArr cimArr : Array Int) : Bool × List Ival :=
  let (widthOK, ov) := modeOverlapsAt sh832 sh216 creArr cimArr lagTable1024
  let muList := List.ofFn fun (kkIdx : Fin 251) =>
    let kk := kkIdx.val
    sumIval 36 fun idxM =>
      let mSigned : Int := Int.ofNat idxM - 17
      let a := mSigned.natAbs
      let b := (1 - mSigned).natAbs
      let k0 := (a + b - 1) / 2
      let evenM : Bool := decide (mSigned % 2 == 0)
      if kk < k0 then zeroI
      else
        let mArr := ov.getD idxM #[]
        sumIval (kk - k0 + 1) fun n1 =>
          let n2 := kk - k0 - n1
          let (reIv, imIv) := (mArr.getD n1 #[]).getD n2 ((0, 0), (0, 0))
          let sr := sqIntIval reIv.1 reIv.2
          let si := sqIntIval imIv.1 imIv.2
          let na := Int.ofNat (risingFact n1 a)
          let nb := Int.ofNat (risingFact n2 b)
          let vIv := ivDivPosL (sr.1 + si.1, sr.2 + si.2) (sh256 * na * nb)
          if evenM then ⟨vIv.1, vIv.2⟩ else ⟨-vIv.2, -vIv.1⟩
  (widthOK, muList)

/-- Computation 2: `computeTigMu` succeeds and returns exactly the table `expected`. -/
def tigMuCheck (creArr cimArr : Array Int) (expected : List Ival) : Bool :=
  let res := computeTigMu creArr cimArr
  res.1 && ivalListEq res.2 expected

/-- `tigMuCheck` returns `true` exactly when `computeTigMu` returns `(true, expected)`. -/
theorem tigMuCheck_iff (creArr cimArr : Array Int) (expected : List Ival) :
    tigMuCheck creArr cimArr expected = true ↔ computeTigMu creArr cimArr = (true, expected) := by
  unfold tigMuCheck
  cases computeTigMu creArr cimArr with
  | mk b l =>
    simp only [Bool.and_eq_true, ivalListEq_iff, Prod.mk.injEq]

/-! ### 5. Scales for the smoothed energy computation (Appendix A.4) -/

/-- Reduce Laguerre integrals from 1024 to 608 fractional bits. -/
def sh416 : Int := (2 : Int) ^ 416
/-- Reduce weighted squared moduli from 576 to 128 fractional bits. -/
def sh448 : Int := (2 : Int) ^ 448
/-- Reduce real and imaginary parts from 800 to 288 fractional bits. -/
def sh512 : Int := (2 : Int) ^ 512
/-- Divide the mode sums at scale 2^1240 to obtain enclosures at scale 2^560. -/
def sh680 : Int := (2 : Int) ^ 680

end HaagerupKernel.Cell
