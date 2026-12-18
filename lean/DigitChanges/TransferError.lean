import DigitChanges.TransferFundamental

/-!
Quantitative error of replacing the scaled signal by the exactly balanced
pattern. The coarser factor 2K+5 in the error suffices for the global
application.
-/
noncomputable section
namespace DigitChanges.Jumps
open MeasureTheory Finset
variable {R : Type*} [CommRing R] {p A t δ ω : ℝ} {K : ℕ} {f : Jumps R}

private theorem constant_on_int (g : ℤ → R) (j : ℤ)
    (h : ∀ r ∈ Finset.Ico (min 0 j) (max 0 j), g (r+1) = g r) :
    g j = g 0 := by
  have he := telescope_int g (show min 0 j ≤ max 0 j from min_le_max)
  rw [sum_eq_zero (fun r hr => sub_eq_zero.mpr (h r hr))] at he
  have he' := sub_eq_zero.mp he.symm
  rcases le_total 0 j with h' | h'
  · rwa [min_eq_left h',max_eq_right h'] at he'
  · rw [min_eq_right h',max_eq_left h'] at he'
    exact he'.symm

private theorem tile_pullback {j : ℤ} (hp : 5 ≤ p) (hA : A ∈ Set.Icc (1:ℝ) 2)
    (hj : j ∈ tiles K) (ht : t ∈ Set.Icc 0 (10*p^2))
    (htj : t ∈ Set.Ico (p^j*A) (p^(j+1)*A))
    (h : ∀ i ∈ tiles K, (p^i)⁻¹ * t ∉
      bad (10*p^2) (fun z => f.step (p*z)) (fun z => -f.step z)) :
    alt j * f.step (t / p^j) = f.step t := by
  let g := fun i : ℤ => (alt i:R) * f.step (t / p^i)
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  suffices ha : g j = g 0 by simpa [g,alt] using ha
  apply constant_on_int
  intro r hr
  have hi : r+1 ∈ tiles K := by
    rw [tiles,mem_Ico] at hj ⊢
    rw [mem_Ico] at hr
    omega
  have hu : t / p^(r+1) ≤ 10*p^2 := by
    rcases le_total 0 (r+1) with hh | hh
    · exact (div_le_self ht.1 (one_le_zpow₀ hp1 hh)).trans ht.2
    · have hle : j ≤ r+1 := by rw [mem_Ico] at hr; omega
      have hdiv : t / p^j < p*A := by
        rw [div_lt_iff₀' (by positivity : 0 < p^j),← mul_assoc,← zpow_add_one₀ hp0.ne']
        exact htj.2
      exact (div_le_div_of_nonneg_left ht.1 (by positivity)
        (zpow_le_zpow_right₀ hp1 hle)).trans
        (hdiv.le.trans (by nlinarith [hA.2,mul_le_mul_of_nonneg_left hA.2 hp0.le]))
  have he : f.step (p * (t / p^(r+1))) = -f.step (t / p^(r+1)) := by
    by_contra hn
    apply h (r+1) hi
    rw [inv_mul_eq_div]
    exact ⟨⟨div_nonneg ht.1 (by positivity),hu⟩,hn⟩
  rw [show p * (t / p^(r+1)) = t / p^r by rw [zpow_add_one₀ hp0.ne']; field_simp] at he
  unfold g
  rw [alt_succ,he,neg_mul,mul_neg]

theorem Safe.error (h : f.Safe p A δ) (hp : 5 ≤ p) (hδ : 0 < δ)
    (hd : discrepancy (10*p^2) (fun t => f.step (p*t)) (fun t => -f.step t) ≤ ω)
    (K : ℕ) :
    discrepancy (10*p^2) ((f.fundamental p A).truncated p K (f.step A)).step f.step ≤
      (2*(K:ℝ)+5) * (p^3 * ω) + cut p K := by
  have hp0 : 0 < p := by linarith
  have hp1 : 1 < p := by linarith
  have hA0 := zero_lt_one.trans_le h.hA.1
  let X := bad (10*p^2) (fun z => f.step (p*z)) (fun z => -f.step z)
  let E := fun i : ℤ => ((p^i)⁻¹ * ·) ⁻¹' X
  have hX : volume X < ⊤ := bad_finite _ _ _
  have hf : volume (⋃ i ∈ tiles K, E i) < ⊤ :=
    measure_biUnion_lt_top (tiles K).finite_toSet
      (fun _ _ => preimage_volume_lt_top (by positivity) hX)
  have hsub : bad (10*p^2) ((f.fundamental p A).truncated p K (f.step A)).step f.step ⊆
      (⋃ i ∈ tiles K, E i) ∪ Set.Icc 0 (cut p K) := by
    intro t ht
    by_cases hc : t ≤ cut p K
    · exact Or.inr ⟨ht.1.1,hc⟩
    have hct := le_of_not_ge hc
    obtain ⟨j,hj,_,htj⟩ := tile_witness hp h.hA hct ht.1.2
    left
    by_contra hn
    apply ht.2
    have hi : t / p^j ∈ Set.Ico A (p*A) := by
      refine ⟨(le_div_iff₀' (by positivity)).mpr htj.1,?_⟩
      rw [div_lt_iff₀' (by positivity : 0 < p^j),← mul_assoc,← zpow_add_one₀ hp0.ne']
      exact htj.2
    rw [(h.pattern hp1.le hδ).on_tile hp1 hA0 hj hct htj,fundamental_step hi]
    exact tile_pullback hp h.hA hj ht.1 htj (fun i hi he => hn (Set.mem_biUnion hi he))
  refine (measureReal_mono hsub (measure_union_lt_top hf measure_Icc_lt_top).ne).trans ?_
  refine (measureReal_union_le _ _).trans (add_le_add ?_ ?_)
  · refine (measureReal_biUnion_finset_le _ E).trans ?_
    calc
      _ ≤ ∑ _ ∈ tiles K, p^3 * ω := by
        refine sum_le_sum ?_
        intro i hi
        unfold E
        rw [preimage_volume_real (by positivity),inv_inv]
        have hle : p^i ≤ p^3 := by
          have hil : i ≤ 3 := by have := (mem_Ico.mp hi).2; omega
          simpa using zpow_le_zpow_right₀ hp1.le hil
        exact mul_le_mul hle hd measureReal_nonneg (by positivity)
      _ = _ := by simp [card_tiles]
  · rw [Real.volume_real_Icc_of_le (by unfold cut; positivity),sub_zero]

theorem Safe.square_error (h : f.Safe p A δ) (hp : 5 ≤ p) (hδ : 0 < δ)
    (hd : discrepancy (10*p^2) (fun t => f.step (p*t)) (fun t => -f.step t) ≤ ω)
    {a : R} (hc : discrepancy (10*p^2) (f.conv f) (fun _ => a) ≤ ω) (K : ℕ) :
    let G := (f.fundamental p A).truncated p K (f.step A)
    discrepancy (10*p^2) (G.conv G) (fun _ => a) ≤
      ((2*(K:ℝ)+6)*f.loc.card+1) * ((2*(K:ℝ)+5)*(p^3 * ω) + cut p K) + ω := by
  intro G
  have hcard : G.loc.card ≤ (2*K+5)*f.loc.card + 1 := by
    refine (truncated_card ..).trans ?_
    gcongr
    exact filter_subset _ _
  have hreal : (G.loc.card:ℝ) + f.loc.card ≤ (2*(K:ℝ)+6)*f.loc.card+1 := by
    have h' : (G.loc.card:ℝ) ≤ (2*(K:ℝ)+5)*f.loc.card + 1 := by exact_mod_cast hcard
    linarith
  refine (discrepancy_triangle _ _ (f.conv f) _).trans (add_le_add ?_ hc)
  exact (G.conv_lip f _).trans (mul_le_mul hreal (h.error hp hδ hd K)
    (discrepancy_nonneg _ _ _) (by positivity))

end DigitChanges.Jumps
