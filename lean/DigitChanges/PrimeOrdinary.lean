import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Log.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Ordinary Mertens estimate by expanding the sum of log n as a divisor sum. -/
noncomputable section
namespace DigitChanges.Mertens
open Finset Chebyshev
open scoped ArithmeticFunction

def total (X : ℕ) := ∑ d ∈ Icc 1 X, Λ d / d

private theorem log_sum {X n : ℕ} (hx : n ≤ X) :
    ∑ d ∈ Ioc 0 X, Λ d * ((n/d:ℕ):ℝ) = ∑ d ∈ Ioc 0 n, Real.log d := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hdiv : (Ioc 0 X).filter (fun d => d ∣ n+1) = (n+1).divisors := by
      ext d
      simp only [mem_filter,mem_Ioc,Nat.mem_divisors]
      exact ⟨fun h => ⟨h.2,by omega⟩, fun h =>
        ⟨⟨Nat.pos_of_dvd_of_pos h.1 (by omega),(Nat.le_of_dvd (by omega) h.1).trans hx⟩,h.1⟩⟩
    rw [← insert_Ioc_right_eq_Ioc_add_one (by omega),sum_insert (by simp),← ih (by omega),
      ← ArithmeticFunction.vonMangoldt_sum,← hdiv,sum_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro d _
    by_cases h : d ∣ n+1
    · rw [Nat.succ_div_of_dvd h,ite_eq_left h,Nat.cast_add,Nat.cast_one]
      ring
    · rw [Nat.succ_div_of_not_dvd h,ite_eq_right h,zero_add]

theorem bounds {X : ℕ} (hx : 0 < X) :
    Real.log X - 1 ≤ total X ∧ total X ≤ Real.log X + (Real.log 4 + 4) := by
  have hx' : (1:ℝ) ≤ X := by exact_mod_cast hx
  have hx0 : 0 < (X:ℝ) := by positivity
  rw [total,show Icc 1 X = Ioc 0 X by ext i; simp; omega]
  constructor
  · apply le_of_mul_le_mul_left _ hx0
    rw [mul_sub,mul_one,mul_sum]
    refine (Real.le_sum_log_nat X).trans ?_
    rw [← log_sum le_rfl]
    apply sum_le_sum
    intro d hd
    have h : 0 < d := (mem_Ioc.mp hd).1
    have hdiv : ((X/d:ℕ):ℝ) ≤ (X:ℝ)/d :=
      (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast Nat.div_mul_le_self X d)
    rw [← mul_div_assoc, mul_comm (X:ℝ), mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hdiv ArithmeticFunction.vonMangoldt_nonneg
  · apply le_of_mul_le_mul_left _ hx0
    have hlog := Real.sum_log_le' hx'
    rw [Nat.floor_natCast,← log_sum le_rfl] at hlog
    have hψ := psi_le_const_mul_self hx0.le
    rw [psi,Nat.floor_natCast,mul_comm (Real.log 4 + 4)] at hψ
    rw [mul_add,mul_sum]
    refine le_trans ?_ (add_le_add hlog hψ)
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro d hd
    have h : 0 < d := (mem_Ioc.mp hd).1
    have hdiv : (X:ℝ)/d ≤ ((X/d:ℕ):ℝ) + 1 := by
      apply (div_le_iff₀ (by positivity)).mpr
      rw [mul_comm]
      exact_mod_cast (Nat.lt_mul_div_succ X h).le
    rw [← mul_div_assoc, mul_comm (X:ℝ), mul_div_assoc]
    have he := mul_le_mul_of_nonneg_left hdiv (ArithmeticFunction.vonMangoldt_nonneg (n:=d))
    linarith only [he]

end DigitChanges.Mertens
