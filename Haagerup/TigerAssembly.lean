/-
Copyright (c) 2026 Alin Galatan. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alin Galatan
-/
module

public import Haagerup.ModePacking

@[expose] public section

/-!
# Assembling the reflected overlaps from per-mode sums

For a fixed mode and degree the proof only needs the intervals along one diagonal
of the packed product. All terms on this diagonal have the same sign. The subtotal
can therefore be checked by adding unsigned intervals and applying the sign once.
-/

set_option warningAsError true

namespace Haagerup.TigerAssembly
open HaagerupKernel HaagerupKernel.Cell Haagerup.ModePacking

/-- One unsigned term of the reflected overlap, including both rising factorials. -/
def contribution (idxM n₁ n₂ : ℕ) (e : (ℤ × ℤ) × (ℤ × ℤ)) : Ival :=
  let m := Int.ofNat idxM - 17
  let sr := sqIntIval e.1.1 e.1.2
  let si := sqIntIval e.2.1 e.2.2
  let na := Int.ofNat (risingFact n₁ m.natAbs)
  let nb := Int.ofNat (risingFact n₂ (1 - m).natAbs)
  let v := ivDivPosL (sr.1 + si.1, sr.2 + si.2) (sh256 * na * nb)
  ⟨v.1, v.2⟩

/-- The sign is determined by the Fourier mode `idxM - 17`. For odd modes
negation reverses the order of the two interval endpoints. -/
def signed (idxM : ℕ) (x : Ival) : Ival :=
  let m := Int.ofNat idxM - 17
  let evenM : Bool := decide (m % 2 == 0)
  if evenM then x else ⟨-x.hi, -x.lo⟩

/-- Signed contribution of a single Fourier mode to degree `k`. -/
def modeSum (idxM k : ℕ) (E : ℕ → ℕ → (ℤ × ℤ) × (ℤ × ℤ)) : Ival :=
  let m := Int.ofNat idxM - 17
  let k₀ := (m.natAbs + (1 - m).natAbs - 1) / 2
  if k < k₀ then zeroI
  else
    signed idxM (sumIval (k - k₀ + 1) fun n₁ =>
      let n₂ := k - k₀ - n₁
      contribution idxM n₁ n₂ (E n₁ n₂))

theorem sumIval_congr {n : ℕ} {f g : ℕ → Ival} (h : ∀ i < n, f i = g i) :
    sumIval n f = sumIval n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumIval, sumIval, ih (fun i hi => h i (by omega)), h n (by omega)]

private theorem signed_add (idxM : ℕ) (x y : Ival) :
    signed idxM (addI x y) = addI (signed idxM x) (signed idxM y) := by
  unfold signed
  dsimp only
  split <;> simp [addI, add_comm]

theorem signed_sumIval (idxM n : ℕ) (f : ℕ → Ival) :
    signed idxM (sumIval n f) = sumIval n fun i => signed idxM (f i) := by
  induction n with
  | zero => simp [sumIval, signed, zeroI]
  | succ n ih => rw [sumIval, signed_add, ih, sumIval]

attribute [local irreducible] Array.ofFn List.ofFn sumIval modeOverlapsAt lagTable1024

/-- The triangular domain from the packed lookup theorem covers every needed diagonal. -/
theorem modeSum_congr {idxM k : ℕ} (hk : k < 251)
    {E F : ℕ → ℕ → (ℤ × ℤ) × (ℤ × ℤ)}
    (h : let m := (idxM : ℤ) - 17
         let k₀ := (m.natAbs + (1 - m).natAbs - 1) / 2
         ∀ n₁ ≤ 250 - k₀, ∀ n₂ ≤ 250 - k₀ - n₁, E n₁ n₂ = F n₁ n₂) :
    modeSum idxM k E = modeSum idxM k F := by
  simp only [modeSum, Int.ofNat_eq_natCast]
  dsimp only at h
  split
  · rfl
  refine congrArg (signed idxM) (sumIval_congr fun n₁ hn₁ => ?_)
  rw [h n₁ (by omega) _ (by omega)]

/-- Express the original array program as a sum of the 36 signed subtotals. -/
theorem computeTigMu_eq (cr ci : Array ℤ) :
    let res := modeOverlapsAt sh832 sh216 cr ci lagTable1024
    computeTigMu cr ci =
      (res.1, List.ofFn fun k : Fin 251 =>
        sumIval 36 fun m => modeSum m k.val fun n₁ n₂ =>
          ((res.2.getD m #[]).getD n₁ #[]).getD n₂ ((0, 0), (0, 0))) := by
  unfold computeTigMu
  cases modeOverlapsAt sh832 sh216 cr ci lagTable1024 with
  | mk ok ov =>
    dsimp only
    refine Prod.ext rfl (congrArg List.ofFn ?_)
    funext k
    refine sumIval_congr fun m _ => ?_
    unfold modeSum
    dsimp only
    split
    · rfl
    rw [signed_sumIval]
    rfl

/-- If every packed subtotal is certified and the sums agree with the stored list,
the reflected-pair checker succeeds on that list. -/
theorem tigMuCheck_of_partials
    (W : ℕ → ℕ → ℕ) (hw : ∀ a < 19, ∀ i < 64, Lag.stripeOK a i (W a i) = true)
    (cr ci : Array ℤ) (Cr Ci : ℕ → ℕ → ℕ → ℤ)
    (hCr : ∀ m < 36, ∀ i < 64, ∀ j < 64, Cr m i j = getCoeff cr m (64 * i + j))
    (hCi : ∀ m < 36, ∀ i < 64, ∀ j < 64, Ci m i j = getCoeff ci m (64 * i + j))
    (hr : ∀ m < 36, ∀ c < 4096, |getCoeff cr m c| ≤ 2 ^ 25)
    (hi : ∀ m < 36, ∀ c < 4096, |getCoeff ci m c| ≤ 2 ^ 25)
    (partials : ℕ → ℕ → Ival)
    (hpartials : ∀ m < 36, ∀ k < 251,
      modeSum m k (entry W m (Cr m) (Ci m)) = partials m k)
    {tigMuList : List Ival}
    (hlist : (List.ofFn fun k : Fin 251 =>
      sumIval 36 (fun m => partials m k.val)) = tigMuList) :
    tigMuCheck cr ci tigMuList = true := by
  rw [tigMuCheck_iff, computeTigMu_eq, ← hlist]
  refine Prod.ext (Lag.mode_widthOK W hw cr ci).2 (congrArg List.ofFn ?_)
  funext k
  refine sumIval_congr fun m hm => ?_
  rw [← hpartials m hm k.val k.isLt]
  exact modeSum_congr k.isLt (modeOverlapsAt_get hw cr ci hm (Cr m) (Ci m)
    (hCr m hm) (hCi m hm) (hr m hm) (hi m hm))

end Haagerup.TigerAssembly
