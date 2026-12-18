import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic

noncomputable section
namespace DigitChanges
open Finset Filter DirichletCharacter
open scoped Topology

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
def charPartial (k : ℕ) (s : ℝ) : ℂ :=
  ∑ i ∈ Icc 1 k, χ i * ((1 / (i:ℝ)^s : ℝ):ℂ)


theorem partial_tendsto {s : ℝ} (hs : 1 < s) :
    Tendsto (fun k => charPartial χ k s) atTop (𝓝 (LFunction χ (s:ℂ))) := by
  have hs' : 1 < (s:ℂ).re := hs
  let f := LSeries.term (fun i : ℕ => χ i) (s:ℂ)
  have hf : Summable f := LSeriesSummable_of_one_lt_re χ hs'
  have he (n : ℕ) : charPartial χ n s = ∑ i ∈ range (n+1), f i := by
    rw [← sum_range_add_sum_Ico f (by omega : 1 ≤ n+1), sum_range_one,
        show f 0 = 0 from rfl, zero_add, charPartial,
        show Icc 1 n = Ico 1 (n+1) by ext; simp]
    apply sum_congr rfl
    intro i hi
    have hi' := (mem_Ico.mp hi).1
    unfold f
    rw [LSeries.term_of_ne_zero (by omega : i ≠ 0), Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_cpow (by positivity), Complex.ofReal_natCast, mul_one_div]
  simp_rw [he]
  rw [LFunction_eq_LSeries χ hs']
  exact hf.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

omit [NeZero q] in
theorem charPartial_continuous (k : ℕ) : Continuous (charPartial χ k) := by
  unfold charPartial
  apply continuous_finsetSum
  intro i hi
  have hi' := (mem_Icc.mp hi).1
  have hi0 : 0 < (i:ℝ) := by exact_mod_cast hi'
  apply continuous_const.mul
  apply Complex.continuous_ofReal.comp
  exact continuous_const.div (by fun_prop) (fun a => (Real.rpow_pos_of_pos hi0 a).ne')

theorem partial_tail {C : ℝ} (hC : 0 < C)
    (hd : ∀ (a b : ℕ) (f : ℕ → ℝ), (∀ i ≥ a, 0 ≤ f i) →
      (∀ i ≥ a, f (i+1) ≤ f i) →
      ‖∑ i ∈ Finset.Icc a b, χ i * (f i : ℂ)‖ ≤ C * f a)
    (m : ℕ) {s : ℝ} (hs : 1 < s) :
    ‖LFunction χ (s:ℂ) - charPartial χ m s‖ ≤ C / ((m:ℝ)+1) := by
  apply le_of_tendsto (((partial_tendsto χ hs).sub_const (charPartial χ m s)).norm)
  filter_upwards [eventually_ge_atTop m] with n hn
  let f : ℕ → ℝ := fun i => 1 / (i:ℝ)^s
  have hb : charPartial χ n s - charPartial χ m s =
      ∑ i ∈ Icc (m+1) n, χ i * (f i : ℂ) := by
    simp only [charPartial, show ∀ a b : ℕ, Icc a b = Ico a (b+1) from
      fun a b => by ext; simp]
    rw [← sum_Ico_consecutive _ (by omega : 1 ≤ m+1) (by omega : m+1 ≤ n+1),
      add_sub_cancel_left]
  change ‖charPartial χ n s - charPartial χ m s‖ ≤ _
  rw [hb]
  apply (hd _ _ f (fun _ _ => by unfold f; positivity) (by
    intro i hi
    have h0 : 0 < (i:ℝ) := by exact_mod_cast (by omega : 0 < i)
    have hs' := zero_lt_one.trans hs
    unfold f
    gcongr
    omega)).trans
  rw [← mul_one_div]
  apply mul_le_mul_of_nonneg_left _ hC.le
  unfold f
  rw [Nat.cast_add,Nat.cast_one]
  apply one_div_le_one_div_of_le (by positivity)
  simpa using Real.rpow_le_rpow_of_exponent_le
    (by simp : 1 ≤ (m:ℝ)+1) hs.le

theorem partial_tail_one (hχ : χ ≠ 1) {C : ℝ} (hC : 0 < C)
    (hd : ∀ (a b : ℕ) (f : ℕ → ℝ), (∀ i ≥ a, 0 ≤ f i) →
      (∀ i ≥ a, f (i+1) ≤ f i) →
      ‖∑ i ∈ Finset.Icc a b, χ i * (f i : ℂ)‖ ≤ C * f a)
    (m : ℕ) : ‖LFunction χ 1 - ∑ i ∈ Icc 1 m, χ i / (i:ℂ)‖ ≤ C / ((m:ℝ)+1) := by
  have hc : Continuous (fun s : ℝ => ‖LFunction χ (s:ℂ) - charPartial χ m s‖) :=
    (((differentiable_LFunction hχ).continuous.comp Complex.continuous_ofReal).sub
      (charPartial_continuous χ m)).norm
  have h := le_of_tendsto (hc.continuousWithinAt (s := Set.Ioi 1) (x := 1)).tendsto
    (Filter.mem_of_superset self_mem_nhdsWithin (fun _ hs => partial_tail χ hC hd m hs))
  simpa [charPartial, div_eq_mul_inv] using h
end DigitChanges
