import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-! Uniform partial summation for nonprincipal characters, including log(n)/n. -/

noncomputable section
namespace DigitChanges
open Finset
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)

include hχ in
private theorem char_period : ∑ i ∈ range q, χ i = 0 := by
  rw [← MulChar.sum_eq_zero_of_ne_one hχ]
  refine sum_bij (fun i _ => (i : ZMod q)) (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro i hi j hj he
    exact ((ZMod.natCast_eq_natCast_iff i j q).mp he).eq_of_lt_of_lt
      (mem_range.mp hi) (mem_range.mp hj)
  · intro t _
    exact ⟨t.val,mem_range.mpr t.val_lt,ZMod.natCast_zmod_val _⟩

include hχ in
private theorem char_prefix (n : ℕ) : ‖∑ i ∈ range n, χ i‖ ≤ (q:ℝ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases lt_or_ge n q with hn|hn
    · refine (norm_sum_le _ _).trans ?_
      refine (sum_le_card_nsmul _ _ (1:ℝ) (fun i _ => χ.norm_le_one _)).trans ?_
      rw [card_range,nsmul_eq_mul,mul_one]
      exact_mod_cast hn.le
    · have h := ih (n-q) (by have := NeZero.pos q; omega)
      rw [← Nat.add_sub_of_le hn,sum_range_add,char_period χ hχ]
      simpa only [Nat.cast_add,ZMod.natCast_self,zero_add] using h

include hχ in
private theorem char_interval (a b : ℕ) : ‖∑ i ∈ Icc a b, χ i‖ ≤ 2*(q:ℝ) := by
  rcases lt_or_ge b a with h|h
  · rw [Icc_eq_empty_of_lt h,sum_empty,norm_zero]
    positivity
  rw [← Ico_add_one_right_eq_Icc,sum_Ico_eq_sub _ (by omega),two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (char_prefix χ hχ _) (char_prefix χ hχ _))

include hχ in
/-- A quantitative finite Dirichlet test. The bound is uniform in both endpoints
and in the decreasing weight, even for empty intervals. -/
theorem char_antitone :
    ∃ C : ℝ, 0 < C ∧ ∀ (a b : ℕ) (f : ℕ → ℝ),
      (∀ i ≥ a, 0 ≤ f i) → (∀ i ≥ a, f (i+1) ≤ f i) →
      ‖∑ i ∈ Icc a b, χ i * (f i : ℂ)‖ ≤ C * f a := by
  let C := 2*(q:ℝ)
  have hC : 0 < C := by unfold C; have := NeZero.pos q; positivity
  refine ⟨C,hC,?_⟩
  intro a b f hn hm
  rcases lt_or_ge b a with h|h
  · rw [Icc_eq_empty_of_lt h,sum_empty,norm_zero]
    exact mul_nonneg hC.le (hn a le_rfl)
  let A (j : ℕ) := ∑ i ∈ Icc a j, χ i
  let B (j : ℕ) := ∑ i ∈ Icc a j, χ i * (f i : ℂ)
  have hmul (j : ℕ) (x : ℝ) (hx : 0 ≤ x) : ‖A j * (x:ℂ)‖ ≤ C*x := by
    rw [norm_mul,Complex.norm_of_nonneg hx]
    exact mul_le_mul_of_nonneg_right (char_interval χ hχ a j) hx
  have herr (j : ℕ) (haj : a ≤ j) :
      ‖B j - A j * (f j : ℂ)‖ ≤ C*(f a - f j) := by
    induction j, haj using Nat.le_induction with
    | base => simp [B,A]
    | succ j hj ih =>
      have he : B (j+1) - A (j+1) * (f (j+1) : ℂ) =
          (B j - A j * (f j : ℂ)) + A j * ((f j - f (j+1) : ℝ) : ℂ) := by
        unfold B A
        rw [sum_Icc_succ_top (by omega),sum_Icc_succ_top (by omega),Complex.ofReal_sub]
        ring
      rw [he]
      refine (norm_add_le _ _).trans ?_
      refine (add_le_add ih (hmul _ _ (sub_nonneg.mpr (hm j hj)))).trans ?_
      exact le_of_eq (by ring)
  change ‖B b‖ ≤ _
  rw [← sub_add_cancel (B b) (A b * (f b : ℂ))]
  exact (norm_add_le _ _).trans ((add_le_add (herr b h) (hmul b _ (hn b h))).trans
    (le_of_eq (by ring)))

include hχ in
/-- A uniform bound for the weighted logarithmic partial sums. -/
theorem char_log_bound :
    ∃ C : ℝ, ∀ n : ℕ, ‖∑ i ∈ Icc 1 n, χ i * (Real.log (i:ℝ) : ℂ) / (i:ℂ)‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := char_antitone χ hχ
  let f (i : ℕ) := Real.log (i:ℝ) / (i:ℝ)
  let g (i : ℕ) := χ i * (Real.log (i:ℝ) : ℂ) / (i:ℂ)
  have hn (i : ℕ) : 0 ≤ f i := div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
  have hm (i : ℕ) (hi : 3 ≤ i) : f (i+1) ≤ f i := by
    have h₁ : Real.exp 1 ≤ i := Real.exp_one_lt_three.le.trans (by exact_mod_cast hi)
    have h₂ : (i:ℝ) ≤ ↑(i+1) := by exact_mod_cast (Nat.le_succ i)
    exact Real.log_div_self_antitoneOn h₁ (h₁.trans h₂) h₂
  refine ⟨(∑ i ∈ Icc 1 2, ‖g i‖) + C*f 3, ?_⟩
  intro n
  change ‖∑ i ∈ Icc 1 n, g i‖ ≤ _
  rcases le_total n 2 with hn₂|hn₂
  · exact (norm_sum_le _ _).trans (le_add_of_le_of_nonneg
      (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hn₂)
        (fun _ _ _ => norm_nonneg _)) (mul_nonneg hC.le (hn 3)))
  have hsplit : ∑ i ∈ Icc 1 n, g i = (∑ i ∈ Icc 1 2, g i) + ∑ i ∈ Icc 3 n, g i := by
    simpa only [Ico_add_one_right_eq_Icc] using
      (sum_Ico_consecutive g (show 1 ≤ 2+1 by decide) (show 2+1 ≤ n+1 by omega)).symm
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) ?_)
  simpa only [f,g,Complex.ofReal_div,Complex.ofReal_natCast,mul_div_assoc] using
    h 3 n f (fun i _ => hn i) hm

#print axioms char_antitone
#print axioms char_log_bound

end DigitChanges
