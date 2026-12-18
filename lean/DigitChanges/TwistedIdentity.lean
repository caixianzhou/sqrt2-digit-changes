import Mathlib

/-! Twisted von Mangoldt convolution on a finite interval. -/

namespace DigitChanges
open Finset
open scoped ArithmeticFunction

private theorem twisted_padded {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {X n : ℕ} (hX : n ≤ X) :
    (∑ i ∈ Icc 1 n, χ i * (Real.log (i:ℝ) : ℂ) / (i:ℂ)) =
      ∑ d ∈ Icc 1 X, (χ d * (Λ d : ℂ) / (d:ℂ)) *
        ∑ j ∈ Icc 1 (n/d), χ j / (j:ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hd : (Icc 1 X).filter (fun d => d ∣ n+1) = (n+1).divisors := by
      ext d
      simp only [mem_filter,mem_Icc,Nat.mem_divisors]
      exact ⟨fun h => ⟨h.2,by omega⟩,fun h =>
        ⟨⟨Nat.pos_of_dvd_of_pos h.1 (by omega),(Nat.le_of_dvd (by omega) h.1).trans hX⟩,h.1⟩⟩
    rw [sum_Icc_succ_top (by omega),ih (by omega),← ArithmeticFunction.vonMangoldt_sum,
      Complex.ofReal_sum,mul_sum,Finset.sum_div,← hd,sum_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro d _
    by_cases he : d ∣ n+1
    · have hprod : d * (n/d+1) = n+1 := by
        rw [← Nat.succ_div_of_dvd he,Nat.mul_div_cancel' he]
      rw [ite_eq_left he,Nat.succ_div_of_dvd he,sum_Icc_succ_top (Nat.succ_pos (n/d)),mul_add]
      congr 1
      rw [div_mul_div_comm,← Nat.cast_mul,hprod]
      have hχ : χ d * χ (n/d+1:ℕ) = χ (n+1:ℕ) := by
        rw [← map_mul,← Nat.cast_mul,hprod]
      rw [mul_right_comm (χ d),hχ]
    · rw [ite_eq_right he,Nat.succ_div_of_not_dvd he,add_zero]

/-- A finite identity, valid for every modulus and every character.
The upper limit n/d is the exact integer quotient. -/
theorem twisted_identity {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (n : ℕ) :
    (∑ i ∈ Finset.Icc 1 n, χ i * (Real.log (i:ℝ) : ℂ) / (i:ℂ)) =
      ∑ d ∈ Finset.Icc 1 n, (χ d * (ArithmeticFunction.vonMangoldt d : ℂ) / (d:ℂ)) *
        ∑ j ∈ Finset.Icc 1 (n/d), χ j / (j:ℂ) :=
  twisted_padded χ (le_refl n)

#print axioms twisted_identity

end DigitChanges
