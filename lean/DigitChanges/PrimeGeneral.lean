import DigitChanges.PrimeScale
import DigitChanges.PrimeInert

/-!
For a sufficiently large fixed A, the interval (⌊X/A⌋, X] has enough
nonresidue primes. The constants may depend on the fixed character.
-/
noncomputable section
namespace DigitChanges
open Filter Finset
open scoped ArithmeticFunction

namespace Mertens
variable {a A M X : ℕ} {C : ℝ}

theorem inert_lower (ha : 0 < a) (hm : a+5 ≤ M) (hA : 0 < A) (hx : A*M ≤ X)
    (hb : ∀ n, ‖twist a n‖ ≤ C)
    (hbig : Real.log 4 + 6 + 2*C + 2 * (∑' d, higher d) ≤ Real.log A) :
    (M:ℝ) ≤ 2 * ((inert a M X).card * Real.log X) := by
  have hm0 : 0 < M := by omega
  have hxm : M ≤ X := (Nat.le_mul_of_pos_left _ hA).trans hx
  have hh := (defect_interval hm0 hxm hb).trans (defect_count ha hm)
  have hl := Real.log_le_log (show 0 < (A:ℝ) * M by positivity)
    (show (A:ℝ)*M ≤ X by exact_mod_cast hx)
  rw [Real.log_mul (by positivity) (by positivity)] at hl
  have hs : 1 ≤ 2 * ((inert a M X).card * (Real.log X / M)) := by
    linarith only [hl,hbig,hh]
  rw [← mul_div_assoc,← mul_div_assoc,le_div_iff₀ (by positivity),one_mul] at hs
  exact hs

theorem scaled_lower (ha : 0 < a) (hm : a+5 ≤ X/A) (hA : 0 < A)
    (hb : ∀ n, ‖twist a n‖ ≤ C)
    (hbig : Real.log 4 + 6 + 2*C + 2 * (∑' d, higher d) ≤ Real.log A) :
    (1 / (4 * (A:ℝ))) * X ≤ (inert a (X/A) X).card * Real.log X := by
  have hl := inert_lower ha hm hA (Nat.mul_div_le X A) hb hbig
  have hm' : (X:ℝ) ≤ 2 * A * ((X/A:ℕ):ℝ) := by
    have hx : X ≤ 2 * A * (X/A) := by
      have h := Nat.mul_le_mul_left A (show X/A + 1 ≤ 2 * (X/A) by omega)
      exact (Nat.lt_mul_div_succ X hA).le.trans (h.trans_eq (by ring))
    exact_mod_cast hx
  rw [one_div,inv_mul_le_iff₀ (by positivity)]
  linarith only [hm',mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) A)]

end Mertens

open Mertens

theorem primeCount_of_twist {b a : ℕ} (hb : 0 < b) (ha : 0 < a)
    (ht : ∃ C : ℝ, ∀ n : ℕ,
      ‖∑ i ∈ Finset.Icc 1 n, Jacobi.χ a i * (Λ i:ℂ) / (i:ℂ)‖ ≤ C) :
    PrimeCount b (a:ℤ) := by
  obtain ⟨C,hC⟩ := ht
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨A,hA,hbig⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (tendsto_atTop.mp hlog (Real.log 4 + 6 + 2*C + 2 * (∑' d, higher d)))).exists
  refine ⟨1 / (4 * (A:ℝ)),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop ((a+b+5)*A)] with X hX
  have hm := (Nat.le_div_iff_mul_le hA).mpr hX
  refine ⟨inert a (X/A) X,scaled_lower ha (by omega) hA hC hbig,?_⟩
  intro p hp
  obtain ⟨⟨h1,h2⟩,h3,h4⟩ := mem_inert.mp hp
  exact ⟨h3,by omega,h2,cast_nonzero_of_lt hb (by omega),Jacobi.power h3 (by omega) h4⟩

theorem primeSupply_of_twist {b a : ℕ} (hb : 0 < b) (ha : 0 < a)
    (ht : ∃ C : ℝ, ∀ n : ℕ,
      ‖∑ i ∈ Finset.Icc 1 n, Jacobi.χ a i * (Λ i:ℂ) / (i:ℂ)‖ ≤ C) :
    PrimeSupply b (a:ℤ) :=
  supply_of_count (primeCount_of_twist hb ha ht)

end DigitChanges
