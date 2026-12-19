/-
Copyright (c) 2026 Alin Galatan. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alin Galatan
-/
module

public import HaagerupKernel.CellKernel

@[expose] public section

/-!
# Nonnegative Taylor series for the Laguerre certificate

The two series in the initial values have the same term update. Evaluating it on
natural numbers lets the kernel use its literal arithmetic throughout the 480
steps. Both specializations are proved equal to the original interval loops.
-/

set_option warningAsError true

namespace Haagerup.Lag

open HaagerupKernel.Cell

/-- Ceiling division for a positive denominator. -/
def upNat (x d : Nat) : Nat :=
  match x with
  | 0 => 0
  | n + 1 => Nat.succ (Nat.div n d)

/-- The term and the sum, with denominators `off + 1024 k`. -/
def series (sNum off : Nat) :
    Nat → Nat → Nat → Nat → Nat → Nat → (Int × Int) × (Int × Int)
  | 0, _, x, y, l, u => ((Int.ofNat x, Int.ofNat y), (Int.ofNat l, Int.ofNat u))
  | r + 1, k, x, y, l, u =>
    let d := off + 1024 * k
    let x' := Nat.div (Nat.mul x sNum) d
    let y' := upNat (Nat.mul y sNum) d
    series sNum off r (Nat.succ k) x' y' (Nat.add l x') (Nat.add u y')

private theorem roundup (x d : Nat) (hd : 0 < d) :
    -(-(Int.ofNat x) / Int.ofNat d) = Int.ofNat (upNat x d) := by
  cases d with
  | zero => omega
  | succ d =>
    cases x with
    | zero => simp [upNat]
    | succ x => rfl

private theorem next (x y s d : Nat) (hd : 0 < d) :
    ivDivPosL (Int.ofNat x * Int.ofNat s, Int.ofNat y * Int.ofNat s) (Int.ofNat d) =
      (Int.ofNat (Nat.div (Nat.mul x s) d), Int.ofNat (upNat (Nat.mul y s) d)) := by
  exact Prod.ext rfl (roundup (Nat.mul y s) d hd)

private theorem expSeries_eq (s r k x y l u : Nat) (hk : 0 < k) :
    series s 0 r k x y l u = expPosLoop (Int.ofNat s) r k (Int.ofNat x, Int.ofNat y)
        (Int.ofNat l, Int.ofNat u) := by
  induction r generalizing k x y l u with
  | zero => rfl
  | succ r ih =>
    rw [series, expPosLoop, Nat.zero_add, next x y s _ (by omega)]
    exact ih _ _ _ _ _ (by omega)

private theorem gammaSeries_eq (a s r k x y l u : Nat) :
    series s (512 * (a + 2)) r k x y l u = gamSeriesLoop (Int.ofNat s) a r k
        (Int.ofNat x, Int.ofNat y) (Int.ofNat l, Int.ofNat u) := by
  induction r generalizing k x y l u with
  | zero => rfl
  | succ r ih =>
    rw [series, gamSeriesLoop, next x y s _ (by omega),
        show 512 * (a + 2 + 2 * k) = 512 * (a + 2) + 1024 * k by omega]
    exact ih _ _ _ _ _

def expAt (i : Nat) : Int × Int :=
  if i == 0 then (dLag, dLag)
  else
    let s := 9 * i * i
    let d := Nat.pow 2 1024
    let (termLast, acc) := series s 0 480 1 d d d d
    let remHi := 2 * (-((-termLast.2 * Int.ofNat s) / Int.ofNat (1024 * 481)))
    let accHi := acc.2 + remHi
    ((dLag * dLag) / accHi, -((-(dLag * dLag)) / acc.1))

private theorem expAt_eq (i : Nat) : expAt i = expNegS i := by
  unfold expAt expNegS
  dsimp only
  have hd : Int.ofNat (Nat.pow 2 1024) = dLag := by decide +kernel
  rw [expSeries_eq _ _ 1 _ _ _ _ (by decide), hd]

def gammaAt (s a : Nat) (t : Int × Int) : (Int × Int) × (Int × Int) :=
  match t with
  | (Int.ofNat x, Int.ofNat y) => series s (512 * (a + 2)) 480 1 x y x y
  | _ => gamSeriesLoop (Int.ofNat s) a 480 1 t t

private theorem gammaAt_eq (s a : Nat) (t : Int × Int) :
    gammaAt s a t = gamSeriesLoop (Int.ofNat s) a 480 1 t t := by
  obtain ⟨x, y⟩ := t
  cases x <;> cases y
  · exact gammaSeries_eq _ _ _ _ _ _ _ _
  all_goals rfl

/-- Initial integral and boundary enclosures without evaluating the array of exponentials. -/
def initial (a i : Nat) : (Int × Int) × (Int × Int) :=
  if i == 0 then ((0, 0), (0, 0))
  else
    let rPowNum := Int.ofNat ((3 * i) ^ (a + 2))
    let rPowDen := (2 : Int) ^ (5 * (a + 2))
    let e := expAt i
    let pref := ivDivPosL (e.1 * rPowNum, e.2 * rPowNum) rPowDen
    let t0 := ivDivPosL (pref.1 * 2, pref.2 * 2) (Int.ofNat (a + 2))
    let s := 9 * i * i
    let (tLast, sAcc) := gammaAt s a t0
    let rem := 2 * (-((-tLast.2 * Int.ofNat s) / Int.ofNat (512 * (a + 2 + 2 * 481))))
    ((sAcc.1, sAcc.2 + rem), pref)

theorem initial_eq (a i : Nat) (hi : i < 65) :
    initial a i = f0AndBdy0 expNegSArr a i := by
  have he : expNegSArr.getD i (0, 0) = expNegS i := by
    have h : i < expNegSArr.size := by rw [expNegSArr, Array.size_ofFn]; exact hi
    simp only [Array.getD, h, ↓reduceDIte]
    exact Array.getElem_ofFn (f := fun j : Fin 65 => expNegS j.val) h
  unfold initial f0AndBdy0
  dsimp only
  rw [he, expAt_eq, gammaAt_eq]

end Haagerup.Lag
