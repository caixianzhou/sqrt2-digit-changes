import DigitChanges.PrimeKernel

/-! Counting primes with χ₈ ≠ 1. Non-prime powers are paid for by ψ−θ. -/
noncomputable section
namespace DigitChanges.PrimeTwo
open Finset Chebyshev
open scoped ArithmeticFunction

def wrong (X : ℕ) : Finset ℕ := (Ioc 0 X).filter (fun p => p.Prime ∧ ch p ≠ 1)

private theorem weight_abs (d m : ℕ) : -2 * Λ d ≤ ch d * Λ d * kernel m := by
  have hb : |ch d * kernel m| ≤ 2 := by
    rw [abs_mul]
    exact (mul_le_mul (abs_le.mpr (ch_bounds d)) (abs_le.mpr (kernel_bounds m))
      (abs_nonneg _) (by norm_num)).trans (by norm_num)
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (abs_le.mp hb).1 ArithmeticFunction.vonMangoldt_nonneg

private theorem point {X d : ℕ} (hd : d ∈ Ioc 0 X) :
    (if d.Prime then Real.log d else 0) ≤
    ch d * Λ d * kernel (X/d) +
      (if d.Prime ∧ d ≤ X/3 then Real.log d else 0) +
      2 * (if d.Prime ∧ d ≤ X/15 then Real.log d else 0) +
      3 * (if d.Prime ∧ ch d ≠ 1 then Real.log X else 0) +
      2 * (if ¬d.Prime then Λ d else 0) := by
  obtain ⟨hd0,hdX⟩ := mem_Ioc.mp hd
  have hl := Real.log_natCast_nonneg d
  have h3 : 3 ≤ X/d ↔ d ≤ X/3 := by
    rw [Nat.le_div_iff_mul_le hd0,Nat.le_div_iff_mul_le (by decide : 0 < 3),mul_comm]
  have h15 : 15 ≤ X/d ↔ d ≤ X/15 := by
    rw [Nat.le_div_iff_mul_le hd0,Nat.le_div_iff_mul_le (by decide : 0 < 15),mul_comm]
  have hw := weight_abs d (X/d)
  by_cases hp : d.Prime
  · have hld : Real.log d ≤ Real.log X := Real.log_le_log (by positivity) (by exact_mod_cast hdX)
    rw [ArithmeticFunction.vonMangoldt_apply_prime hp] at hw
    simp only [hp,ite_true, true_and,not_true_eq_false,ite_false,
      ArithmeticFunction.vonMangoldt_apply_prime hp,← h3,← h15]
    by_cases h : ch d = 1
    · simp only [h,ne_eq,not_true_eq_false,ite_false,one_mul,mul_zero,add_zero]
      by_cases h₁ : 15 ≤ X/d
      · rw [ite_eq_left h₁,ite_eq_left (show 3 ≤ X/d by omega)]
        rw [h,one_mul] at hw
        linarith
      rw [ite_eq_right h₁]
      by_cases h₂ : 3 ≤ X/d
      · rw [ite_eq_left h₂]
        linarith [mul_nonneg hl (kernel_middle h₂ (lt_of_not_ge h₁))]
      have he := kernel_small (show 1 ≤ X/d from (Nat.le_div_iff_mul_le hd0).mpr (by simpa))
        (lt_of_not_ge h₂)
      rw [ite_eq_right h₂,he]
      linarith
    · rw [ite_eq_left h]
      split_ifs <;> linarith
  · simp only [hp,ite_false,false_and,not_false_eq_true,ite_true]
    linarith

private theorem cutoff {X m : ℕ} (hm : m ≤ X) :
    (∑ d ∈ Ioc 0 X, if d.Prime ∧ d ≤ m then Real.log d else 0) = θ m := by
  rw [← sum_filter,theta,Nat.floor_natCast]
  congr 1
  ext d
  simp only [mem_filter,mem_Ioc]
  exact ⟨fun h => ⟨⟨h.1.1,h.2.2⟩,h.2.1⟩,
    fun h => ⟨⟨h.1.1,h.1.2.trans hm⟩,h.2,h.1.2⟩⟩

theorem count_weight (X : ℕ) :
    θ X ≤ 4 * Real.log X + θ (X/3:ℕ) + 2 * θ (X/15:ℕ) +
    3 * ((wrong X).card * Real.log X) + 2 * (ψ X - θ X) := by
  have h := sum_le_sum (s:=Ioc 0 X) (fun _ hd => point hd)
  simp only [sum_add_distrib,← mul_sum] at h
  rw [cutoff (Nat.div_le_self X 3),cutoff (Nat.div_le_self X 15)] at h
  have hw : (∑ d ∈ Ioc 0 X, if d.Prime ∧ ch d ≠ 1 then Real.log X else 0) =
      (wrong X).card * Real.log X := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]; rfl
  have hn : (∑ d ∈ Ioc 0 X, if ¬d.Prime then Λ d else 0) = ψ X - θ X := by
    rw [psi_sub_theta_eq_sum_not_prime,Nat.floor_natCast,sum_filter]
  have ht : (∑ d ∈ Ioc 0 X, if d.Prime then Real.log d else 0) = θ X := by
    rw [theta,Nat.floor_natCast,sum_filter]
  rw [hw,hn,ht] at h
  linarith only [h,weighted_two X]

theorem cheby_total {X : ℕ} (hX : 2 ≤ X) :
    (X:ℝ) * Real.log 2 / 15 ≤
      3 * ((wrong X).card * Real.log X) + 12 * Real.sqrt X * Real.log X := by
  have hx' : (2:ℝ) ≤ X := by exact_mod_cast hX
  have h1 : (1:ℝ) ≤ X := by linarith
  have h2 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow]; norm_num
  have h3 : ((X/3:ℕ):ℝ) * 3 ≤ X := by exact_mod_cast Nat.div_mul_le_self X 3
  have h15 : ((X/15:ℕ):ℝ) * 15 ≤ X := by exact_mod_cast Nat.div_mul_le_self X 15
  have ht (m : ℕ) : θ m ≤ (2 * Real.log 2) * (m:ℝ) := by
    rw [← h2]
    exact theta_le_log4_mul_x (by positivity)
  have hlog : Real.log ((X:ℝ)+1) ≤ 2 * Real.log X := by
    have hh := Real.log_le_log (by positivity : 0 < (X:ℝ)+1)
      (show (X:ℝ)+1 ≤ (X:ℝ)^2 by nlinarith)
    rw [Real.log_pow] at hh
    simpa using hh
  have hl := Real.log_natCast_nonneg X
  have hl2 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  have hs := le_mul_of_one_le_left hl (Real.one_le_sqrt.mpr h1)
  linarith only [count_weight X,theta_ge X,psi_sub_theta_le h1,ht (X/3),ht (X/15),
    mul_le_mul_of_nonneg_right h3 hl2,mul_le_mul_of_nonneg_right h15 hl2,hlog,hs]

end DigitChanges.PrimeTwo
