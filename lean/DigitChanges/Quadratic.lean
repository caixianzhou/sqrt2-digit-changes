import DigitChanges.Digits
import Mathlib

/-! Reduction of an arbitrary real quadratic irrational to a positive
nonsquare integer radicand. The integer multiplier q may have either sign
so both real roots are covered. -/

namespace DigitChanges
open Polynomial

def AllSigned : Prop := ∀ {b : ℕ}, 1 < b → ∀ a : ℕ, 0 < a → ¬ IsSquare a →
  SignedBound b (Real.sqrt a)

/-- A positive integer multiplier can be absorbed into the radicand. -/
theorem signed_multiple (hs : AllSigned) {b : ℕ} (hb : 1 < b)
    {D : ℕ} (hD : 0 < D) (hn : ¬ IsSquare D) (u : ℕ) (hu : 0 < u) :
    SignedBound b ((u:ℝ) * Real.sqrt D) := by
  have he : Real.sqrt ((u^2*D : ℕ):ℝ) = (u:ℝ) * Real.sqrt D := by
    rw [Nat.cast_mul,Nat.cast_pow,Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity)]
  have hn' : ¬ IsSquare (u^2*D) := irrational_sqrt_natCast_iff.mp
    (he.symm ▸ (irrational_sqrt_natCast_iff.mpr hn).natCast_mul hu.ne')
  rw [← he]
  exact hs hb _ (by positivity) hn'

theorem quadratic_radical {ξ : ℝ} (hx : Irrational ξ) {A B C : ℤ} (hA : A ≠ 0)
    (he : (A:ℝ)*ξ^2 + B*ξ + C = 0) :
    ∃ q a : ℤ, q ≠ 0 ∧ ∃ D : ℕ, 0 < D ∧ ¬ IsSquare D ∧
      (q:ℝ)*ξ - a = Real.sqrt D := by
  let d : ℤ := B^2 - 4*A*C
  let y := ((2*A:ℤ):ℝ)*ξ + B
  have hq : 2*A ≠ 0 := mul_ne_zero (by decide) hA
  have hs : y^2 = (d:ℝ) := by
    unfold y d
    push_cast
    linear_combination (4*(A:ℝ)) * he
  have hy : Irrational y := (hx.intCast_mul hq).add_intCast B
  have hd : 0 < d := by
    have hr : (0:ℝ) < d := hs ▸ sq_pos_of_ne_zero hy.ne_zero
    exact_mod_cast hr
  have hd' : 0 < d.toNat := by omega
  have heq : Real.sqrt (d.toNat:ℝ) = |y| := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg hd.le,← hs, Real.sqrt_sq_eq_abs]
  have har : Irrational (Real.sqrt (d.toNat:ℝ)) := by
    rw [heq]
    rcases le_total 0 y with h|h
    · rwa [abs_of_nonneg h]
    · rw [abs_of_nonpos h]
      exact hy.neg
  have hn := irrational_sqrt_natCast_iff.mp har
  rcases le_total 0 y with h|h
  · refine ⟨2*A,-B,hq,d.toNat,hd',hn,?_⟩
    rw [heq,abs_of_nonneg h, Int.cast_neg,sub_neg_eq_add]
  · refine ⟨-(2*A),B,neg_ne_zero.mpr hq,d.toNat,hd',hn,?_⟩
    rw [heq,abs_of_nonpos h, Int.cast_neg]
    unfold y
    ring

/-- Shift changes for any irrational real root of a quadratic with integer coefficients. -/
theorem quadratic_integer_of_all_signed (hs : AllSigned) {b : ℕ} [NeZero b]
    (hb : 1 < b) {ξ : ℝ} (hx : Irrational ξ) {A B C : ℤ} (hA : A ≠ 0)
    (he : (A:ℝ)*ξ^2 + B*ξ + C = 0) (P : ℕ) (hP : 0 < P) :
    ShiftBound (Real.digits (Int.fract ξ) b) P := by
  obtain ⟨q,a,hq,D,hD,hn,h⟩ := quadratic_radical hx hA he
  exact quadratic_of_signed hb ξ q a hq 1 D (by decide) (by simpa using h)
    (signed_multiple hs hb hD hn) P hP

theorem degree_two_integer {ξ : ℝ} (h : (minpoly ℚ ξ).natDegree = 2) :
    Irrational ξ ∧ ∃ A B C : ℤ, A ≠ 0 ∧ (A:ℝ)*ξ^2 + B*ξ + C = 0 := by
  have hx : Irrational ξ := by
    rintro ⟨q,hq⟩
    have h₁ : (minpoly ℚ ξ).natDegree = 1 := minpoly.natDegree_eq_one_iff.mpr
      ⟨q,by simpa using hq⟩
    omega
  refine ⟨hx,?_⟩
  let f := minpoly ℚ ξ
  have hi : IsIntegral ℚ ξ := by
    by_contra hn
    rw [minpoly.eq_zero hn] at h
    simp at h
  have h₂ : f.coeff 2 = 1 := by
    change f.natDegree = 2 at h
    rw [← h,coeff_natDegree]
    exact (minpoly.monic hi).leadingCoeff
  have he := minpoly.aeval ℚ ξ
  change aeval ξ f = 0 at he
  rw [aeval_eq_sum_range, show f.natDegree = 2 from h] at he
  norm_num [Finset.sum_range_succ,Algebra.smul_def,h₂] at he
  let r := f.coeff 1
  let s := f.coeff 0
  have hr : 0 < (r.den:ℝ) := by exact_mod_cast r.den_pos
  have hs : 0 < (s.den:ℝ) := by exact_mod_cast s.den_pos
  refine ⟨(r.den:ℤ)*s.den,r.num*s.den,s.num*r.den,by positivity,?_⟩
  have he' : (s:ℝ) + r*ξ + ξ^2 = 0 := he
  rw [Rat.cast_def,Rat.cast_def] at he'
  field_simp at he'
  push_cast
  convert he' using 1 <;> ring

/-- Corollary for real algebraic numbers of degree two over the rationals. -/
theorem quadratic_degree_two_of_all_signed (hs : AllSigned) {b : ℕ} [NeZero b]
    (hb : 1 < b) {ξ : ℝ} (hx : (minpoly ℚ ξ).natDegree = 2) (P : ℕ) (hP : 0 < P) :
    ShiftBound (Real.digits (Int.fract ξ) b) P := by
  obtain ⟨hir,A,B,C,hA,he⟩ := degree_two_integer hx
  exact quadratic_integer_of_all_signed hs hb hir hA he P hP

#print axioms quadratic_integer_of_all_signed
#print axioms quadratic_degree_two_of_all_signed

end DigitChanges
