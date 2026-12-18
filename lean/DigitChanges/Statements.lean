import DigitChanges.Digits
import Mathlib

/-! Exact equivalence of the internal representation and bound predicates
with the indexing, signed series and real powers in the manuscript. -/

namespace DigitChanges
open Finset
noncomputable section

/-- The first fractional digit is digit ξ b 1. Index 0 is unused. -/
def digit (ξ : ℝ) (b : ℕ) [NeZero b] (i : ℕ) : Fin b :=
  Real.digits (Int.fract ξ) b (i-1)

theorem digit_expansion {b : ℕ} [NeZero b] (hb : 1 < b) (ξ : ℝ) :
    (∑' i : ℕ, ((digit ξ b (i+1)).val:ℝ) / (b:ℝ)^(i+1)) = ξ - ⌊ξ⌋ := by
  have hx : Int.fract ξ ∈ Set.Ico (0:ℝ) 1 := ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩
  have h := Real.ofDigits_digits hb hx
  simpa only [digit,Nat.add_sub_cancel,Real.ofDigits,Real.ofDigitsTerm,div_eq_mul_inv] using
    h.trans (eq_sub_of_add_eq (Int.fract_add_floor ξ))

def manuscriptPhi (N : ℕ) : ℝ :=
  Real.log N ^ (7/2:ℝ) / Real.log (Real.log N) ^ (9/2:ℝ)

theorem phi_eq {N : ℕ} (hN : 3 ≤ N) : Phi N = manuscriptPhi N := by
  have hl : 1 < Real.log N :=
    (Real.lt_log_iff_exp_lt (by positivity : 0 < (N:ℝ))).mpr
      (Real.exp_one_lt_three.trans_le (by exact_mod_cast hN))
  have hr : 0 < Real.log N := by linarith
  unfold Phi manuscriptPhi
  rw [show (7/2:ℝ) = ((3:ℕ):ℝ) + 1/2 by norm_num,
      show (9/2:ℝ) = ((4:ℕ):ℝ) + 1/2 by norm_num,
      Real.rpow_add hr,Real.rpow_add (Real.log_pos hl),
      Real.rpow_natCast,Real.rpow_natCast,Real.sqrt_eq_rpow,Real.sqrt_eq_rpow]

theorem signed_series {b B : ℕ} (hb : 1 < b) {d : ℕ → ℤ}
    (hd : ∀ i, |d i| ≤ (B:ℤ)) :
    (∑' i : ℕ, (d i:ℝ) / (b:ℝ)^i) =
      (d 0:ℝ) + ∑' i : ℕ, (d (i+1):ℝ) * ((b:ℝ)^(i+1))⁻¹ := by
  have hb' : 1 < (b:ℝ) := by exact_mod_cast hb
  have hs : Summable (fun i : ℕ => (d i:ℝ) / (b:ℝ)^i) := by
    apply Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (by positivity : 0 ≤ (b:ℝ)⁻¹)
        (inv_lt_one_of_one_lt₀ hb')).mul_left (B:ℝ))
    intro i
    rw [Real.norm_eq_abs,div_eq_mul_inv,abs_mul,inv_pow,
        abs_of_pos (by positivity : 0 < ((b:ℝ)^i)⁻¹)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd i) (by positivity)
  rw [hs.tsum_eq_zero_add]
  simp only [pow_zero,div_eq_mul_inv,inv_one,mul_one]

private theorem card_one_based (N : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    #{i ∈ range N | P (i+1)} = #{i ∈ Icc 1 N | P i} := by
  refine card_bij (fun i _ => i+1) ?_ ?_ ?_
  · intro i hi
    obtain ⟨hi,hp⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.succ_pos _,mem_range.mp hi⟩,hp⟩
  · intro i _ j _ he
    exact Nat.add_right_cancel he
  · intro j hj
    obtain ⟨hj,hp⟩ := mem_filter.mp hj
    obtain ⟨hl,hu⟩ := mem_Icc.mp hj
    have he : j-1+1 = j := by omega
    exact ⟨j-1,mem_filter.mpr ⟨mem_range.mpr (by omega),he.symm ▸ hp⟩,he⟩

theorem support_interval (d : ℕ → ℤ) (N : ℕ) :
    supportSize d N = #{i ∈ Icc 1 N | d i ≠ 0} :=
  card_one_based N (fun i => d i ≠ 0)

theorem mismatch_interval {b : ℕ} [NeZero b] (ξ : ℝ) (P N : ℕ) :
    mismatch (Real.digits (Int.fract ξ) b) P N =
      #{i ∈ Icc 1 N | digit ξ b i ≠ digit ξ b (i+P)} := by
  rw [← card_one_based N (fun i => digit ξ b i ≠ digit ξ b (i+P))]
  unfold mismatch
  congr 1
  apply filter_congr
  intro i _
  rw [show i+1+P = i+P+1 by omega]
  simp only [digit,Nat.add_sub_cancel]
  exact ne_comm

theorem signed_iff {b : ℕ} {ξ : ℝ} (hb : 1 < b) :
    SignedBound b ξ ↔ ∀ B : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ d : ℕ → ℤ,
      (∀ i, |d i| ≤ (B:ℤ)) → (∑' i : ℕ, (d i:ℝ) / (b:ℝ)^i) = ξ →
      c * manuscriptPhi N ≤ (#{i ∈ Icc 1 N | d i ≠ 0} : ℝ) := by
  constructor
  · intro h B
    obtain ⟨c,hc,N₀,hbnd⟩ := h B
    refine ⟨c,hc,max N₀ 3,?_⟩
    intro N hN d hd he
    rw [signed_series hb hd] at he
    rw [← phi_eq (le_trans (le_max_right _ _) hN),← support_interval]
    exact hbnd N (le_trans (le_max_left _ _) hN) d hd he
  · intro h B
    obtain ⟨c,hc,N₀,hbnd⟩ := h B
    refine ⟨c,hc,max N₀ 3,?_⟩
    intro N hN d hd he
    rw [phi_eq (le_trans (le_max_right _ _) hN),support_interval]
    exact hbnd N (le_trans (le_max_left _ _) hN) d hd ((signed_series hb hd).trans he)

theorem shift_iff {b : ℕ} [NeZero b] {ξ : ℝ} {P : ℕ} :
    ShiftBound (Real.digits (Int.fract ξ) b) P ↔
      ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
        c * manuscriptPhi N ≤ (#{i ∈ Icc 1 N | digit ξ b i ≠ digit ξ b (i+P)} : ℝ) := by
  constructor
  · rintro ⟨c,hc,N₀,hbnd⟩
    refine ⟨c,hc,max N₀ 3,?_⟩
    intro N hN
    rw [← phi_eq (le_trans (le_max_right _ _) hN),← mismatch_interval]
    exact hbnd N (le_trans (le_max_left _ _) hN)
  · rintro ⟨c,hc,N₀,hbnd⟩
    refine ⟨c,hc,max N₀ 3,?_⟩
    intro N hN
    rw [phi_eq (le_trans (le_max_right _ _) hN),mismatch_interval]
    exact hbnd N (le_trans (le_max_left _ _) hN)

#print axioms digit_expansion
#print axioms signed_iff
#print axioms shift_iff

end
end DigitChanges
