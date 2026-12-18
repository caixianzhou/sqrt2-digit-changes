import DigitChanges.LocalTruncate

/-! Uniform choice of an endpoint avoiding every jump orbit. -/

noncomputable section
open MeasureTheory
namespace DigitChanges.Jumps

def clearance (m : ℕ) : ℝ := 1 / (100 * (m + 1 : ℝ))

theorem clearance_pos (m : ℕ) : 0 < clearance m := by unfold clearance; positivity

theorem clearance_le (m : ℕ) : clearance m ≤ 1/100 := by
  unfold clearance
  apply one_div_le_one_div_of_le (by norm_num)
  linarith [Nat.cast_nonneg (α := ℝ) m]

theorem choose_clear {m : ℕ} {s : Finset ℝ} (hs : s.card ≤ 4*m) :
    ∃ B ∈ Set.Icc (1 : ℝ) 2, ∀ z ∈ s, clearance m ≤ |z-B| := by
  let E (z : ℝ) := Set.Icc (z-clearance m) (z+clearance m)
  by_contra! hn
  have hsub : Set.Icc (1 : ℝ) 2 ⊆ ⋃ z ∈ s, E z := by
    intro x hx
    obtain ⟨z,hz,hlt⟩ := hn x hx
    rw [abs_lt] at hlt
    exact Set.mem_biUnion hz ⟨by linarith, by linarith⟩
  have hfin : volume (⋃ z ∈ s, E z) < ⊤ :=
    measure_biUnion_lt_top s.finite_toSet (fun _ _ => measure_Icc_lt_top)
  have hv := (measureReal_mono hsub hfin.ne).trans (measureReal_biUnion_finset_le s E)
  have hvz (z : ℝ) : volume.real (E z) = 2 * clearance m := by
    unfold E
    rw [Real.volume_real_Icc_of_le (by linarith [clearance_pos m])]
    ring
  rw [Real.volume_real_Icc_of_le (by norm_num)] at hv
  simp only [hvz,Finset.sum_const,nsmul_eq_mul] at hv
  have hs' : (s.card : ℝ) ≤ 4*m := by exact_mod_cast hs
  unfold clearance at hv
  field_simp at hv
  linarith [Nat.cast_nonneg (α := ℝ) m]

theorem Pattern.clear {R : Type*} [CommRing R] {F : Jumps R} {p A : ℝ} {v : R}
    (h : F.Pattern p A v) (hp : 5 ≤ p) (hA : A ∈ Set.Icc (1 : ℝ) 2) :
    ∃ B ∈ Set.Icc (1 : ℝ) 2, ∀ x ∈ F.loc, ∀ j : ℤ,
      clearance F.loc.card ≤ |p^j*x-B| ∧ clearance F.loc.card ≤ |p^j*x-p*B| := by
  have hp0 : 0 < p := by linarith
  have hp' : 1 ≤ p := by linarith
  let S := F.loc ∪ F.loc.image (fun x => p^(-1 : ℤ)*x)
  have hs : S.card ≤ 4*F.loc.card := by
    refine (Finset.card_union_le _ _).trans ?_
    have hi := Finset.card_image_le (f := fun x => p^(-1 : ℤ)*x) (s := F.loc)
    omega
  obtain ⟨B,hB,hclear⟩ := choose_clear hs
  have hleft (x : ℝ) (hx : x ∈ F.loc) (j : ℤ) :
      clearance F.loc.card ≤ |p^j*x-B| := by
    obtain ⟨hx₁,hx₂⟩ := h.interior x hx
    have hx0 : 0 < x := by linarith [hA.1]
    have hle := clearance_le F.loc.card
    by_cases hj : j = 0
    · simpa [hj] using hclear x (Finset.mem_union_left _ hx)
    by_cases hj' : j = -1
    · subst j
      exact hclear _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))
    rcases lt_or_ge j 0 with hneg | hpos
    · have hlt : p^j*x ≤ 2/p := by
        calc
          _ ≤ p^(-2 : ℤ)*(p*2) := by
            exact mul_le_mul (zpow_le_zpow_right₀ hp' (by omega))
              (hx₂.le.trans (by gcongr; exact hA.2)) hx0.le (by positivity)
          _ = 2/p := by rw [zpow_neg]; norm_num; field_simp
      have hsmall : 2 / p ≤ 2/5 := by gcongr
      exact le_trans (by linarith [hB.1]) (neg_le_abs (p^j*x-B))
    · have hgt : p ≤ p^j*x := by
        calc
          _ = p^(1 : ℤ)*1 := by simp
          _ ≤ p^j*x := mul_le_mul (zpow_le_zpow_right₀ hp' (by omega))
            (by linarith [hA.1]) (by norm_num) (by positivity)
      exact le_trans (by linarith [hB.2]) (le_abs_self (p^j*x-B))
  refine ⟨B,hB, fun x hx j => ⟨hleft x hx j, ?_⟩⟩
  have he : p^j*x-p*B = p*(p^(j-1)*x-B) := by
    rw [zpow_sub_one₀ hp0.ne']
    field_simp
  rw [he,abs_mul,abs_of_pos hp0]
  exact (hleft x hx (j-1)).trans (le_mul_of_one_le_left (abs_nonneg _) hp')

end DigitChanges.Jumps
