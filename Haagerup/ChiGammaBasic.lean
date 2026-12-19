/- Copyright (c) 2026 Alin Galatan. Released under Apache 2.0 license. -/
module

public import HaagerupKernel.CellKernel
public import Mathlib.Data.Nat.Factorial.Basic

@[expose] public section

/-! Kernel arithmetic for the 36 triangular arrays of Fourier-mode samples. -/

set_option warningAsError true
set_option exponentiation.threshold 2048

namespace Haagerup.ChiPacked
open HaagerupKernel.Cell

/-- Two interval endpoints per component at scale `2^560`. -/
abbrev GammaIntervals := ℕ → ℕ → ℕ → (ℤ × ℤ) × (ℤ × ℤ)

/-- The real and imaginary samples at scale `2^512`, indexed by mode and radial indices. -/
abbrev GammaSamples := ℕ → ℕ → ℕ → ℤ × ℤ

/-- The nonzero diagonals are indexed by `m = 0,…,35`, with signed frequency `m-17`. -/
def offset (m : ℕ) : ℕ :=
  (((m:ℤ)-17).natAbs + (1-((m:ℤ)-17)).natAbs - 1) / 2

/-- The interface to a calculation of the fine overlap intervals, in lookup order. -/
def Matches (cr ci : Array ℤ) (E : GammaIntervals) : Prop :=
  ∀ m < 36, ∀ a ≤ 250 - offset m, ∀ b ≤ 250 - offset m - a,
    ((((modeOverlapsAt sh416 sh680 cr ci lagTable1024).2.getD m #[]).getD a #[]).getD
      b ((0,0),(0,0))) = E m a b

def divisor (m a b : ℕ) : ℕ :=
  Nat.shiftLeft (Nat.div (a+b+offset m).factorial (Nat.mul a.factorial b.factorial)) 48

def coordOK (d : ℕ) (iv : ℤ × ℤ) (z : ℤ) : Bool :=
  let center := z * Int.ofNat d
  Nat.ble z.natAbs (Nat.pow 2 520) &&
    decide (center - Int.ofNat d ≤ iv.1) &&
    decide (iv.2 ≤ center + Int.ofNat d)

/-- Optional witness generation using the original midpoint rule. Correctness
still requires the independent integer inequalities checked below. -/
def candidate (E : GammaIntervals) : GammaSamples := fun m a b =>
  let d := Int.ofNat (divisor m a b)
  ((toMid (E m a b).1 d).2, (toMid (E m a b).2 d).2)

/-- Optional witness layout with one word per radial row. For each `b`, the
low 522 bits are the biased real part and the next 522 the biased imaginary
part, both biased by `2^520`. Slot zero is least significant. -/
def unpackGamma (words : ℕ → ℕ → ℕ) : GammaSamples := fun m a b =>
  let w := Nat.shiftRight (words m a) (Nat.mul b 1044)
  (Int.ofNat (Nat.mod w (Nat.pow 2 522)) - 2^520,
   Int.ofNat (Nat.mod (Nat.shiftRight w 522) (Nat.pow 2 522)) - 2^520)

/-- Check both coordinates of one entry. -/
def sampleOK (E : GammaIntervals) (S : GammaSamples) (m a b : ℕ) : Bool :=
  let d := divisor m a b
  let iv := E m a b
  let z := S m a b
  coordOK d iv.1 z.1 && coordOK d iv.2 z.2

def allBelow (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | i+1 => f i && allBelow f i

theorem allBelow_spec (f : ℕ → Bool) (n : ℕ) :
    allBelow f n = true ↔ ∀ i < n, f i = true := by
  induction n with
  | zero => simp [allBelow]
  | succ n ih =>
    rw [allBelow, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨hl,hr⟩ i hi
      obtain rfl | h := Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi)
      · exact hl
      · exact hr i h
    · exact fun h => ⟨h n (Nat.lt_succ_self _), fun i hi => h i (by omega)⟩

/-- One small unit of kernel evaluation, with fixed left radial index. -/
def gammaStripeOK (E : GammaIntervals) (S : GammaSamples) (m a : ℕ) : Bool :=
  allBelow (sampleOK E S m a) (250 - offset m - a + 1)

/-- The family of checks over the 36 triangular arrays. -/
def GammaOK (E : GammaIntervals) (S : GammaSamples) : Prop :=
  ∀ m < 36, ∀ a ≤ 250 - offset m, gammaStripeOK E S m a = true

/-- Map a matrix index to its stored triangular sample. Only the band is read. -/
def sampleAt (S : GammaSamples) (k i j : ℕ) : ℤ × ℤ :=
  S (i+17-j) (min i j) (min (k+1-i) (k-j))

def realAt (S : GammaSamples) (k i j : ℕ) : ℤ := (sampleAt S k i j).1
def imagAt (S : GammaSamples) (k i j : ℕ) : ℤ := (sampleAt S k i j).2

end Haagerup.ChiPacked
