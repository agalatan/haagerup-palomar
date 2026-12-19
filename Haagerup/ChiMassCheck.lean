/- Copyright (c) 2026 Alin Galatan. Released under Apache 2.0 license. -/
module

public import Haagerup.ChiCheck

@[expose] public section

/-!
# An integer upper bound for the energy of an entire odd degree

Only 36 diagonals of the unrotated matrix are needed. Smoothing weights
are rounded up at 192 bits. The last division rounds the total up once
at the 128-bit scale used for the energy intervals.
-/
set_option warningAsError true
set_option exponentiation.threshold 2048

namespace Haagerup.ChiPacked
noncomputable section

namespace Mass

/-- Ceiling division for a positive denominator. -/
def up (x d : ℕ) : ℕ := Nat.div (Nat.add x (Nat.sub d 1)) d

/-- A majorant of (87841/98209)^(2n), in units of 2⁻¹⁹². -/
def weight : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ) (2^192)
    (fun _ x => up (Nat.mul x (87841^2)) (98209^2))

def fold (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i s => Nat.add s (f i)) n

def term (k : ℕ) (r s : ℕ → ℕ → ℤ) (i j : ℕ) : ℕ :=
  let x := Nat.succ (r i j).natAbs
  let y := Nat.succ (s i j).natAbs
  let w := evalAt (2*k+1-i-j) weight
  Nat.mul (Nat.mul (Nat.add (Nat.mul x x) (Nat.mul y y))
    (Nat.mul (bin (k+1) i) (bin k j))) w

/-- Sum over the band −17 ≤ i−j ≤ 18. -/
def numerator (k : ℕ) (r s : ℕ → ℕ → ℤ) : ℕ :=
  fold (k+2) fun i => evalAt i fun a =>
    let lo := Nat.sub a 18
    let hi := min (k+1) (a+18)
    fold (hi-lo) fun t => evalAt (lo+t) (term k r s a)

end Mass

/-- Upper bound on 2^128 times the total energy of degree 2k+1. -/
def massCap (k : ℕ) (r s : ℕ → ℕ → ℤ) : ℕ :=
  Mass.up (Mass.numerator k r s) (Nat.mul (k+1) (2^1088))

/-- When a suffix is present, its total energy is at most 2⁻³⁸.
This compares integer upper and lower bounds at the common scale 2¹²⁸. -/
def gapOK (k : ℕ) (r s : ℕ → ℕ → ℤ) (e : ℕ → HaagerupKernel.Ival) : Bool :=
  if retained k ≤ min (2*k+1) (250-k) then
    decide ((massCap k r s : ℤ) ≤ HaagerupKernel.Cell.sumInt (retained k) (fun j => (e j).lo) + 2^90)
  else true

def checkedDegree (k : ℕ) (r s : ℕ → ℕ → ℤ) (e : ℕ → HaagerupKernel.Ival) : Prop :=
  degreeOK k r s e = true ∧ gapOK k r s e = true

end
end Haagerup.ChiPacked
