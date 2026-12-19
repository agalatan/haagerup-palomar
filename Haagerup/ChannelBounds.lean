/-
Copyright (c) 2026 Alin Galatan. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alin Galatan
-/
module

public import Haagerup.Alternating
public import Haagerup.HeadSamples
public import Haagerup.Parameters

@[expose] public section

/-!
# Cancellation and alternating sums in the six-channel mixture

All inputs come from the same head and tail estimates as the Grothendieck bound.
-/

set_option warningAsError true
namespace Haagerup
open Finset Haagerup.Data

noncomputable section

/-- The mixture with the six fixed weights in Table 1. -/
def weightedSeries (h : Fin 6 → ℕ → ℝ) (n : ℕ) : ℝ := ∑ p, (wQ p : ℝ) * h p n

/-- Contribution of the two reflected channels to the first nonlinear coefficient. -/
def reflectedPart (h : Fin 6 → ℕ → ℝ) : ℝ :=
  (wQ 3 : ℝ) * h 3 1 + (wQ 4 : ℝ) * h 4 1

namespace Head

def Readings (h : Fin 6 → ℕ → ℝ) : Prop :=
  Accurate (h 0) (smooth tcellRows p0Sparse d0Sparse) ∧
  Accurate (h 1) (smooth tcellRows p1Sparse d1Sparse) ∧
  Accurate (h 2) (phase p2Sparse d12Sparse) ∧
  Accurate (h 3) (reflected tigMuList r3Sparse d12Sparse) ∧
  Accurate (h 4) (reflected tigMuList r4Sparse d12Sparse) ∧
  Accurate (h 5) (smooth tcellRows p5Sparse d12Sparse)

def coeffCentre : Fin 6 → ℤ
  | 0 => -57423
  | 1 => -151310
  | 2 => -38831729
  | 3 => 6145049
  | 4 => 1205473
  | 5 => -542090

def altCentre : Fin 6 → ℤ
  | 2 => 71112804
  | 3 | 4 => 71290128
  | _ => 71191988

theorem estimates {h : Fin 6 → ℕ → ℝ} (hr : Readings h) (p : Fin 6) :
    |100000000 * h p 1 - (coeffCentre p : ℝ)| ≤ 17 ∧
    |100000000 * (∑ k ∈ range 251, (-1 : ℝ) ^ k * h p k) - (altCentre p : ℝ)| ≤ 17 := by
  obtain ⟨e0, e1, e2, e3, e4, e5⟩ := hr
  obtain ⟨v0, v1, v2, v3, v4, v5⟩ := samples_ok
  fin_cases p
  · exact e0.enclose v0
  · exact e1.enclose v1
  · exact e2.enclose v2
  · exact e3.enclose v3
  · exact e4.enclose v4
  · exact e5.enclose v5

theorem cancellation {h : Fin 6 → ℕ → ℝ} (hr : Readings h) :
    let A := reflectedPart h
    let B := weightedSeries h 1 - A
    687.25 < 10^6 * A ∧ 10^6 * A < 687.28 ∧
    -686.18 < 10^6 * B ∧ 10^6 * B < -685.85 ∧
    1.08 < 10^6 * weightedSeries h 1 ∧ 10^6 * weightedSeries h 1 < 1.43 := by
  have bound (p : Fin 6) := abs_le.mp (estimates hr p).1
  have h0 := bound 0
  have h1 := bound 1
  have h2 := bound 2
  have h3 := bound 3
  have h4 := bound 4
  have h5 := bound 5
  norm_num [reflectedPart, weightedSeries, Fin.sum_univ_six, wQ, d12Q, coeffCentre]
    at h0 h1 h2 h3 h4 h5 ⊢
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith only [h0, h1, h2, h3, h4, h5]

theorem alternating_bounds {h : Fin 6 → ℕ → ℝ} (hr : Readings h)
    (hs : ∀ p, Summable fun n ↦ |h p n|) (ht : ∀ p, ∑' n, |h p (n + 251)| ≤ (tailQ p : ℝ))
    (p : Fin 6) :
    |100000000 * alternating (h p) - (altCentre p : ℝ)| ≤ 17 + 100000000 * (tailQ p : ℝ) := by
  have ht' := abs_le.mp ((abs_alternating_sub_head_le (hs p) 251).trans (ht p))
  have he := abs_le.mp (estimates hr p).2
  rw [abs_le]
  constructor <;> linarith only [ht', he]

theorem mixture_ceiling {h : Fin 6 → ℕ → ℝ} (hr : Readings h)
    (hs : ∀ p, Summable fun n ↦ |h p n|) (ht : ∀ p, ∑' n, |h p (n + 251)| ≤ (tailQ p : ℝ)) :
    alternating (weightedSeries h) < 0.711975455 := by
  unfold weightedSeries
  rw [alternating_mix (fun p ↦ (wQ p : ℝ)) hs]
  have upper (p : Fin 6) := (abs_le.mp (alternating_bounds hr hs ht p)).2
  have h0 := upper 0
  have h1 := upper 1
  have h2 := upper 2
  have h3 := upper 3
  have h4 := upper 4
  have h5 := upper 5
  norm_num [Fin.sum_univ_six, wQ, d12Q, tailQ, altCentre] at h0 h1 h2 h3 h4 h5 ⊢
  linarith only [h0, h1, h2, h3, h4, h5]

end Head
end
end Haagerup
