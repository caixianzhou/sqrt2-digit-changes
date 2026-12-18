import DigitChanges.Local

/-! The extra-representation argument by isolating the jump of two clusters. -/

noncomputable section
namespace DigitChanges.Jumps

variable {R : Type*} [CommRing R] (F : Jumps R)

open Classical in
/-- The total weight from the part satisfying a predicate. -/
def mass (L : ℝ → Prop) : R := ∑ x ∈ F.loc, if L x then F.weight x else 0

/-- Change in a square on an interval containing precisely two cross blocks. -/
theorem conv_cross {L S : ℝ → Prop} {a b : ℝ} (hab : a ≤ b)
    (hdisj : ∀ x ∈ F.loc, L x → S x → False)
    (hiff : ∀ x ∈ F.loc, ∀ y ∈ F.loc,
      x + y ∈ Set.Ioc a b ↔ (L x ∧ S y) ∨ (S x ∧ L y)) :
    F.conv F b - F.conv F a = 2 * F.mass L * F.mass S := by
  classical
  rw [conv_double, conv_double, ← Finset.sum_sub_distrib,
    two_mul, add_mul, mul_comm (F.mass L) (F.mass S)]
  conv_rhs => lhs; rw [mul_comm]
  simp only [mass, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro x hx
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro y hy
  have hxy := hiff x hx y hy
  have dx := hdisj x hx
  have dy := hdisj y hy
  simp only [Set.mem_Ioc] at hxy
  by_cases h₁ : x+y ≤ a
  · have h₂ : x+y ≤ b := h₁.trans hab
    simp only [ite_eq_left h₁, ite_eq_left h₂, sub_self]
    split_ifs <;> first | simp | tauto
    all_goals exfalso; grind
  by_cases h₂ : x+y ≤ b
  · have h := hxy.mp ⟨lt_of_not_ge h₁,h₂⟩
    rcases h with ⟨hL, hS⟩ | ⟨hS, hL⟩
    · simp [h₁, h₂, hL, hS, show ¬ S x from dx hL, show ¬ L y from fun h => dy h hS, mul_comm]
    · simp [h₁, h₂, hL, hS, show ¬ L x from fun h => dx h hS, show ¬ S y from dy hL, mul_comm]
  simp only [ite_eq_right h₁, ite_eq_right h₂, sub_self]
  split_ifs <;> first | simp | tauto
  all_goals exfalso; grind

/-- Two end intervals of agreement force an additional representation in the window.
The points are returned in decreasing order. -/
theorem extra_pair {M a b c d : ℝ} {L S : ℝ → Prop} {u : R}
    (ha : 0 ≤ a) (hd : d ≤ M) (hbc : b ≤ c)
    (he₁ : discrepancy M (F.conv F) (fun _ => u) < b - a)
    (he₂ : discrepancy M (F.conv F) (fun _ => u) < d - c)
    (hdisj : ∀ x ∈ F.loc, L x → S x → False)
    (hin : ∀ x ∈ F.loc, ∀ y ∈ F.loc, L x → S y → x + y ∈ Set.Icc b c)
    (hnz : 2 * F.mass L * F.mass S ≠ 0) :
    ∃ s ∈ F.loc, ∃ t ∈ F.loc, t ≤ s ∧ s+t ∈ Set.Icc a d ∧
      ¬ ((L s ∧ S t) ∨ (S s ∧ L t)) := by
  have hab : a < b := by
    exact sub_pos.mp ((discrepancy_nonneg _ _ _).trans_lt he₁)
  have hcd : c < d := by
    exact sub_pos.mp ((discrepancy_nonneg _ _ _).trans_lt he₂)
  obtain ⟨l, hl, el⟩ := exists_agree ha (hbc.trans (hcd.le.trans hd)) he₁
  obtain ⟨r, hr, er⟩ := exists_agree ((ha.trans hab.le).trans hbc) hd he₂
  by_contra hnone
  have hiff : ∀ x ∈ F.loc, ∀ y ∈ F.loc,
      x + y ∈ Set.Ioc l r ↔ (L x ∧ S y) ∨ (S x ∧ L y) := by
    intro x hx y hy
    constructor
    · intro hv
      have hv' : x + y ∈ Set.Icc a d :=
        ⟨(hl.1.trans hv.1).le, hv.2.trans hr.2.le⟩
      by_cases h : y ≤ x
      · exact by_contradiction (fun he => hnone ⟨x,hx,y,hy,h,hv',he⟩)
      · have h' : (L y ∧ S x) ∨ (S y ∧ L x) := by
          by_contra he
          exact hnone ⟨y,hy,x,hx,le_of_not_ge h,add_comm x y ▸ hv',he⟩
        tauto
    · intro hv
      have hw : x + y ∈ Set.Icc b c := by
        rcases hv with ⟨hL,hS⟩ | ⟨hS,hL⟩
        · exact hin x hx y hy hL hS
        · rw [add_comm]
          exact hin y hy x hx hL hS
      exact ⟨hl.2.trans_le hw.1, hw.2.trans hr.1.le⟩
  have he := F.conv_cross (hl.2.le.trans (hbc.trans hr.1.le)) hdisj hiff
  rw [el, er, sub_self] at he
  exact hnz he.symm

end DigitChanges.Jumps
