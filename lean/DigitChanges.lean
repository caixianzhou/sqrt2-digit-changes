import DigitChanges.Eight
import DigitChanges.Sharpness
import DigitChanges.General
import DigitChanges.LocalModel
import DigitChanges.Statements

/-!
# Digit changes of quadratic irrationals via modular convolution (v2)

The main results use one-based indices, true real powers, and the
ordinary base-b digits of the fractional part. All thresholds in the
signed theorem precede the quantifier over expansions.
-/

noncomputable section
namespace DigitChanges
open Finset

/-- Theorem 3.1, in terms of the left jumps of a function on [1,p). -/
theorem local_jump : FunctionLocalJumpBound :=
  local_jump_function LocalCount.jump_bound

/-- Theorem 1.1. The constant term is bounded but does not count. -/
theorem main_theorem (u : ℕ) (hu : 0 < u) (B : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ d : ℕ → ℤ,
      (∀ i, |d i| ≤ (B : ℤ)) →
      (∑' i : ℕ, (d i:ℝ) / (10:ℝ)^i) = u * Real.sqrt 2 →
      c * manuscriptPhi N ≤ (#{i ∈ Icc 1 N | d i ≠ 0} : ℝ) := by
  simpa only [Nat.cast_ofNat] using
    (signed_iff (b:=10) (by decide)).mp (signed_decimal u hu) B

/-- Corollary 1.2 for each fixed positive shift in the decimal digits of √2. -/
theorem decimal_corollary (P : ℕ) (hP : 0 < P) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      c * manuscriptPhi N ≤
        (#{i ∈ Icc 1 N | digit (Real.sqrt 2) 10 i ≠ digit (Real.sqrt 2) 10 (i+P)} : ℝ) :=
  shift_iff.mp (decimal_changes P hP)

/-- The signed expansion estimate of Section 2 in every integer base. -/
theorem signed_general {b D u : ℕ} (hb : 1 < b) (hD : 0 < D)
    (hn : ¬ IsSquare D) (hu : 0 < u) (B : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ d : ℕ → ℤ,
      (∀ i, |d i| ≤ (B : ℤ)) →
      (∑' i : ℕ, (d i:ℝ) / (b:ℝ)^i) = u * Real.sqrt D →
      c * manuscriptPhi N ≤ (#{i ∈ Icc 1 N | d i ≠ 0} : ℝ) :=
  (signed_iff hb).mp (signed_multiple all_signed hb hD hn u hu) B

/-- Corollary 7.3. Degree two is over ℚ, with no prescribed representation. -/
theorem quadratic_corollary {b : ℕ} [NeZero b] (hb : 1 < b) {ξ : ℝ}
    (hξ : (minpoly ℚ ξ).natDegree = 2) (P : ℕ) (hP : 0 < P) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      c * manuscriptPhi N ≤
        (#{i ∈ Icc 1 N | digit ξ b i ≠ digit ξ b (i+P)} : ℝ) :=
  shift_iff.mp (quadratic_changes hb hξ P hP)

#print axioms main_theorem
#print axioms decimal_corollary
#print axioms signed_general
#print axioms quadratic_corollary
#print axioms local_jump
#print axioms fourPrimePaths
#print axioms modular_steps
#print axioms LocalCount.split_atoms

end DigitChanges
