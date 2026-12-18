import DigitChanges.CharBound
import DigitChanges.Harmonic
import DigitChanges.TwistedIdentity

noncomputable section
namespace DigitChanges
open Finset DirichletCharacter
open scoped ArithmeticFunction

/-- Weighted Mertens bound for a nonprincipal character. The proof needs
only the ordinary Chebyshev upper bound and L(1,χ) ≠ 0. -/
theorem twisted_mertens {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    ∃ C : ℝ, ∀ n : ℕ, ‖∑ i ∈ Icc 1 n, χ i * (Λ i:ℂ) / (i:ℂ)‖ ≤ C := by
  obtain ⟨C,hC,hd⟩ := char_antitone χ hχ
  obtain ⟨B,hB⟩ := char_log_bound χ hχ
  have hL := norm_pos_iff.mpr (LFunction_ne_zero_of_one_le_re χ
    (s:=1) (.inl hχ) (by simp))
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hB 1)
  have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  refine ⟨(B + C * (Real.log 4 + 4)) / ‖LFunction χ 1‖,fun n => ?_⟩
  by_cases hn : n = 0
  · subst n
    simp only [show Icc 1 (0:ℕ) = ∅ by decide, sum_empty, norm_zero]
    positivity
  have hn' : 0 < (n:ℝ) := by positivity
  let f (d : ℕ) := χ d * (Λ d:ℂ) / (d:ℂ)
  let g (m : ℕ) := ∑ i ∈ Icc 1 m, χ i / (i:ℂ)
  have he (d : ℕ) (hd' : d ∈ Icc 1 n) :
      ‖f d * (LFunction χ 1 - g (n/d))‖ ≤ Λ d * C / (n:ℝ) := by
    have hd0 : 0 < d := (mem_Icc.mp hd').1
    have hφ : 0 ≤ Λ d := ArithmeticFunction.vonMangoldt_nonneg
    have hdn : (n:ℝ) < d * (((n/d:ℕ):ℝ)+1) := by
      exact_mod_cast Nat.lt_mul_div_succ n hd0
    have h1 : ‖f d‖ ≤ Λ d / (d:ℝ) := by
      unfold f
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hφ,
        Complex.norm_natCast]
      exact div_le_div_of_nonneg_right
        (mul_le_of_le_one_left hφ (χ.norm_le_one _)) (by positivity)
    rw [norm_mul]
    apply (mul_le_mul h1 (partial_tail_one χ hχ hC hd (n/d)) (norm_nonneg _)
      (by positivity)).trans
    rw [div_mul_div_comm]
    exact div_le_div_of_nonneg_left (by positivity) hn' hdn.le
  have hsum : ∑ d ∈ Icc 1 n, Λ d ≤ (Real.log 4 + 4) * n := by
    have hh := Chebyshev.psi_le_const_mul_self hn'.le
    rw [Chebyshev.psi_eq_sum_Icc,Nat.floor_natCast] at hh
    exact (sum_le_sum_of_subset_of_nonneg
      (Icc_subset_Icc (Nat.zero_le _) le_rfl) (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)).trans hh
  change ‖∑ d ∈ Icc 1 n, f d‖ ≤ _
  rw [le_div_iff₀ hL, ← norm_mul, sum_mul]
  have hmain : ‖∑ d ∈ Icc 1 n, f d * g (n/d)‖ ≤ B := by
    have hz := hB n
    rw [twisted_identity] at hz
    exact hz
  have herr : ‖∑ d ∈ Icc 1 n, f d * (LFunction χ 1 - g (n/d))‖ ≤
      C * (Real.log 4 + 4) := by
    apply ((norm_sum_le _ _).trans (sum_le_sum he)).trans
    rw [← sum_div, ← sum_mul, div_le_iff₀ hn']
    exact (mul_le_mul_of_nonneg_right hsum hC.le).trans (le_of_eq (by ring))
  simp only [mul_sub,sum_sub_distrib] at herr
  exact (norm_le_norm_sub_add _ _).trans (by rw [add_comm]; exact add_le_add hmain herr)

#print axioms twisted_mertens
end DigitChanges
