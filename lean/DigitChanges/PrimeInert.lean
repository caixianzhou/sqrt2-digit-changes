import DigitChanges.PrimeOrdinary
import DigitChanges.Jacobi
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-! Quantitative lower bound for the primes where the Jacobi character
equals −1. Only bounded twisted Mertens sums are needed here. -/
noncomputable section
namespace DigitChanges.Mertens
open Finset
open scoped ArithmeticFunction

def higher (n : ℕ) : ℝ := (if n.Prime then 0 else Λ n) / n

theorem higher_nonneg (n : ℕ) : 0 ≤ higher n := by
  apply div_nonneg _ (Nat.cast_nonneg _)
  split
  · exact le_rfl
  · exact ArithmeticFunction.vonMangoldt_nonneg

theorem higher_summable : Summable higher := by
  have h := ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div (0:ZMod 1)
  refine h.congr ?_
  intro n
  have hn : (n:ZMod 1) = 0 := Subsingleton.elim _ _
  simp [higher,ArithmeticFunction.vonMangoldt.residueClass,Set.indicator,hn]

def defect (a d : ℕ) : ℝ := (1 - (Jacobi.χ a d).re) * (Λ d / d)
def twist (a X : ℕ) : ℂ :=
  ∑ d ∈ Icc 1 X, Jacobi.χ a d * (Λ d:ℂ) / (d:ℂ)

theorem defect_sum (a X : ℕ) :
    ∑ d ∈ Icc 1 X, defect a d = total X - (twist a X).re := by
  rw [total,twist,Complex.re_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro d _
  rw [mul_div_assoc,← Complex.ofReal_natCast,← Complex.ofReal_div,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,defect]
  ring

theorem defect_interval {a M X : ℕ} {C : ℝ} (hm : 0 < M) (hx : M ≤ X)
    (hb : ∀ n, ‖twist a n‖ ≤ C) :
    Real.log X - Real.log M - (Real.log 4 + 5) - 2*C ≤ ∑ d ∈ Ioc M X, defect a d := by
  have hu : Icc 1 M ∪ Ioc M X = Icc 1 X := by
    ext d
    simp only [mem_union,mem_Icc,mem_Ioc]
    omega
  have hdis : Disjoint (Icc 1 M) (Ioc M X) :=
    disjoint_left.mpr fun _ hd h => (mem_Ioc.mp h).1.not_ge (mem_Icc.mp hd).2
  have he := sum_union (f:=defect a) hdis
  rw [hu,defect_sum,defect_sum] at he
  have ht (n : ℕ) := abs_le.mp ((Complex.abs_re_le_norm _).trans (hb n))
  linarith only [he,(ht M).1,(ht X).2,(bounds hm).2,(bounds (hm.trans_le hx)).1]

open Classical in
def inert (a M X : ℕ) := (Ioc M X).filter (fun p : ℕ => p.Prime ∧ Jacobi.χ a p = -1)

open Classical in
theorem mem_inert {a M X p : ℕ} :
    p ∈ inert a M X ↔ (M < p ∧ p ≤ X) ∧ p.Prime ∧ Jacobi.χ a p = -1 := by
  simp [inert]

open Classical in
private theorem defect_upper {a M X d : ℕ} (ha : 0 < a) (hm : a+5 ≤ M) (hd : d ∈ Ioc M X) :
    defect a d ≤ 2 * higher d +
      2 * (if d.Prime ∧ Jacobi.χ a d = -1 then Real.log X / M else 0) := by
  have ⟨hdM,hdX⟩ := mem_Ioc.mp hd
  have hd0 : 0 < d := by omega
  have hm0 : 0 < M := by omega
  by_cases hp : d.Prime
  · rcases Jacobi.at_prime hp (by omega) (by omega : a < d) ha with h|h
    · norm_num [defect,higher,h,hp]
    · have hl : Real.log d / d ≤ Real.log X / M :=
        (div_le_div_of_nonneg_right
          (Real.log_le_log (by positivity) (show (d:ℝ) ≤ X by exact_mod_cast hdX))
          (Nat.cast_nonneg d)).trans
          (div_le_div_of_nonneg_left (Real.log_natCast_nonneg _) (by positivity)
            (by exact_mod_cast hdM.le))
      simp only [defect,higher,h,hp,ite_true,Complex.neg_re,Complex.one_re,
        ArithmeticFunction.vonMangoldt_apply_prime hp,true_and,zero_div]
      linarith
  · have hl : 1 - (Jacobi.χ a d).re ≤ 2 := by
      rcases Jacobi.trichotomy a d with h|h|h <;> rw [h] <;> norm_num
    have hn : 0 ≤ Λ d / d := div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
    simpa [defect,higher,hp] using mul_le_mul_of_nonneg_right hl hn

theorem defect_count {a M X : ℕ} (ha : 0 < a) (hm : a+5 ≤ M) :
    ∑ d ∈ Ioc M X, defect a d ≤ 2 * (∑' d, higher d) +
      2 * ((inert a M X).card * (Real.log X / M)) := by
  classical
  have h := sum_le_sum (s:=Ioc M X) (fun _ hd => defect_upper ha hm hd)
  rw [sum_add_distrib,← mul_sum,← mul_sum,← sum_filter,sum_const,nsmul_eq_mul] at h
  refine h.trans (add_le_add ?_ le_rfl)
  exact mul_le_mul_of_nonneg_left
    (higher_summable.sum_le_tsum _ (fun d _ => higher_nonneg d)) (by norm_num)

end DigitChanges.Mertens
