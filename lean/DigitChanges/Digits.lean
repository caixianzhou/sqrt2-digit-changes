import Mathlib.Analysis.Real.OfDigits
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

noncomputable section
namespace DigitChanges
open Finset
def Phi (N : ℕ) : ℝ :=
  Real.log N ^ 3 * Real.sqrt (Real.log N) /
    (Real.log (Real.log N) ^ 4 * Real.sqrt (Real.log (Real.log N)))

def supportSize (d : ℕ → ℤ) (N : ℕ) : ℕ := #{i ∈ range N | d (i+1) ≠ 0}

def SignedBound (b : ℕ) (ξ : ℝ) : Prop :=
  ∀ B : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ d : ℕ → ℤ,
    (∀ i, |d i| ≤ (B : ℤ)) →
    (d 0 : ℝ) + (∑' i : ℕ, (d (i+1) : ℝ) * ((b : ℝ)^(i+1))⁻¹) = ξ →
    c * Phi N ≤ (supportSize d N : ℝ)

def mismatch {b : ℕ} (a : ℕ → Fin b) (P N : ℕ) : ℕ :=
  #{i ∈ range N | a (i+P) ≠ a i}

def ShiftBound {b : ℕ} (a : ℕ → Fin b) (P : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, c * Phi N ≤ (mismatch a P N : ℝ)

def diff {b : ℕ} (a : ℕ → Fin b) (P : ℕ) (q t : ℤ) : ℕ → ℤ
 | 0 => t
 | i+1 => q * ((a (i+P)).val - (a i).val)

theorem diff_ne {b : ℕ} (a : ℕ → Fin b) (P : ℕ) (q t : ℤ) (hq : q ≠ 0) (N : ℕ) :
    supportSize (diff a P q t) N = mismatch a P N := by
  simp [supportSize, mismatch, diff, hq, sub_eq_zero, Fin.val_inj]

theorem diff_bd {b : ℕ} (a : ℕ → Fin b) (P : ℕ) (q t : ℤ) (i : ℕ) :
    |diff a P q t i| ≤ ((t.natAbs + q.natAbs * b : ℕ) : ℤ) := by
  cases i with
  | zero => simp only [diff, Nat.cast_add, Int.natCast_natAbs]; exact le_add_of_nonneg_right (by positivity)
  | succ i =>
    rw [diff, abs_mul]
    push_cast
    have hd : |((a (i+P)).val : ℤ) - (a i).val| ≤ (b : ℤ) := by
      have h1 := (a (i+P)).isLt
      have h2 := (a i).isLt
      exact abs_le.mpr ⟨by omega, by omega⟩
    have := mul_le_mul_of_nonneg_left hd (abs_nonneg q)
    simpa only [Int.natCast_natAbs] using this.trans (le_add_of_nonneg_left (abs_nonneg t))

theorem diff_value {b : ℕ} (a : ℕ → Fin b) (P : ℕ) (q t : ℤ) :
    (∑' i : ℕ, (diff a P q t (i+1) : ℝ) * ((b : ℝ)^(i+1))⁻¹) =
      (q : ℝ) * (Real.ofDigits (fun i => a (i+P)) - Real.ofDigits a) := by
  unfold Real.ofDigits
  rw [← Summable.tsum_sub Real.summable_ofDigitsTerm Real.summable_ofDigitsTerm,
    ← tsum_mul_left]
  apply tsum_congr
  intro i
  simp only [diff, Real.ofDigitsTerm, Int.cast_mul, Int.cast_sub, Int.cast_natCast]
  ring


theorem difference_constant {b : ℕ} [NeZero b] (hb : 1 < b) (ξ : ℝ) (P : ℕ) :
    ∃ t : ℤ, (t : ℝ) +
      (Real.ofDigits (fun i => Real.digits (Int.fract ξ) b (i+P)) -
        Real.ofDigits (Real.digits (Int.fract ξ) b)) = ((b : ℝ)^P - 1) * ξ := by
  have hx : Int.fract ξ ∈ Set.Ico (0:ℝ) 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have h := Real.ofDigits_eq_sum_add_ofDigits (Real.digits (Int.fract ξ) b) P
  have hb' : (b : ℝ)^P ≠ 0 := by positivity
  have hz := congrArg (fun y : ℝ => (b : ℝ)^P * y) h
  change (b : ℝ)^P * Real.ofDigits (Real.digits (Int.fract ξ) b) = (b : ℝ)^P * (_ + _) at hz
  rw [Real.ofDigits_digits hb hx, mul_add, Real.ofDigits_digits_sum_eq hx,
      ← mul_assoc, mul_inv_cancel₀ hb', one_mul] at hz
  refine ⟨((b : ℤ)^P-1) * ⌊ξ⌋ + (⌊(b : ℝ)^P * Int.fract ξ⌋₊ : ℤ), ?_⟩
  rw [Real.ofDigits_digits hb hx]
  push_cast
  linear_combination -hz + ((b:ℝ)^P - 1) * Int.floor_add_fract ξ

theorem shift_of_signed {b : ℕ} [NeZero b] (hb : 1 < b) (ξ : ℝ) (P : ℕ)
    (q a : ℤ) (hq : q ≠ 0)
    (hs : SignedBound b (((b : ℝ)^P - 1) * ((q : ℝ) * ξ - a))) :
    ShiftBound (Real.digits (Int.fract ξ) b) P := by
  obtain ⟨z,hz⟩ := difference_constant hb ξ P
  let t := q*z - ((b:ℤ)^P - 1)*a
  let s := Real.digits (Int.fract ξ) b
  obtain ⟨c, hc, N₀, hN⟩ := hs (t.natAbs + q.natAbs * b)
  refine ⟨c, hc, N₀, fun N h => ?_⟩
  rw [← diff_ne s P q t hq N]
  apply hN N h _ (diff_bd s P q t)
  rw [diff_value, diff]
  unfold t s
  push_cast
  linear_combination (q:ℝ) * hz

theorem decimal_of_signed
    (hs : ∀ u : ℕ, 0 < u → SignedBound 10 ((u:ℝ) * Real.sqrt 2))
    (P : ℕ) (hp : 0 < P) :
    ShiftBound (Real.digits (Int.fract (Real.sqrt 2)) 10) P := by
  apply shift_of_signed (by decide) _ _ 1 0 one_ne_zero
  have hb : 1 < (10:ℕ)^P := one_lt_pow₀ (by decide) hp.ne'
  have h := hs (10^P - 1) (by omega)
  rw [Nat.cast_sub hb.le, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] at h
  simpa using h

theorem quadratic_of_signed {b : ℕ} [NeZero b] (hb : 1 < b) (ξ : ℝ)
    (q a : ℤ) (hq : q ≠ 0) (t Δ : ℕ) (ht : 0 < t)
    (he : (q:ℝ) * ξ - a = (t:ℝ) * Real.sqrt Δ)
    (hs : ∀ u : ℕ, 0 < u → SignedBound b ((u:ℝ) * Real.sqrt Δ))
    (P : ℕ) (hp : 0 < P) :
    ShiftBound (Real.digits (Int.fract ξ) b) P := by
  apply shift_of_signed hb ξ P q a hq
  have hpow : 1 < b^P := one_lt_pow₀ hb hp.ne'
  have h := hs ((b^P-1)*t) (Nat.mul_pos (by omega) ht)
  rw [Nat.cast_mul, Nat.cast_sub hpow.le, Nat.cast_pow, Nat.cast_one, mul_assoc] at h
  rw [he]
  exact h

end DigitChanges
