import DigitChanges.LocalTruncate
import DigitChanges.LocalScale

/-! Decreasing the precision for finite fundamental data (Lemma 3.2). -/

noncomputable section
open MeasureTheory
namespace DigitChanges.Jumps
variable {R : Type*} [CommRing R]

theorem tile_witness {p A t : ℝ} {K : ℕ} (hp : 5 ≤ p)
    (hA : A ∈ Set.Icc (1 : ℝ) 2) (ht : cut p K ≤ t) (ht' : t ≤ 10*p^2) :
    ∃ j ∈ tiles K, p^j ≤ 10*p^2 ∧ t ∈ Set.Ico (p^j*A) (p^(j+1)*A) := by
  have hp' : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hA0 : 0 < A := by linarith [hA.1]
  have ht0 : 0 < t := (show 0 < cut p K by unfold cut; positivity).trans_le ht
  obtain ⟨j,hj,hj'⟩ := exists_mem_Ico_zpow (div_pos ht0 hA0) hp'
  have hjt := (le_div_iff₀ hA0).mp hj
  have hjt' := (div_lt_iff₀ hA0).mp hj'
  have htop : p^j ≤ 10*p^2 :=
    le_trans (le_mul_of_one_le_right (by positivity) hA.1) (hjt.trans ht')
  refine ⟨j, Finset.mem_Ico.mpr ⟨?_,?_⟩, htop, hjt, hjt'⟩
  · by_contra! h
    have hlow : j+1+1 ≤ -((2*K : ℕ) : ℤ) := by omega
    have hh : p^(j+1)*A ≤ cut p K := by
      calc
        _ ≤ p^(j+1)*p := by gcongr; linarith [hA.2]
        _ = p^(j+1+1) := (zpow_add_one₀ hp0.ne' _).symm
        _ ≤ p^(-((2*K : ℕ) : ℤ)) := zpow_le_zpow_right₀ hp'.le hlow
        _ = _ := by rw [zpow_neg, zpow_natCast, cut, one_div]
    exact hjt'.not_ge (hh.trans ht)
  · by_contra! h
    have h4 : p^4 ≤ 10*p^2 := by
      simpa using (zpow_le_zpow_right₀ hp'.le h).trans htop
    have h10 : 10 < p^2 := by nlinarith
    have hmul := mul_lt_mul_of_pos_right h10 (show 0 < p^2 by positivity)
    nlinarith

theorem tile_sum {p : ℝ} (hp : 2 ≤ p) (s : Finset ℤ) {B : ℝ}
    (hB : 0 ≤ B) (hs : ∀ j ∈ s, p^j ≤ B) : ∑ j ∈ s, p^j ≤ 2*B := by
  have hp1 : 1 ≤ p := by linarith
  have hp0 : 0 < p := by linarith
  induction s using Finset.induction_on_max generalizing B with
  | empty => simp; positivity
  | insert a s ha ih =>
    have hmax := hs a (Finset.mem_insert_self _ _)
    have h' : ∀ j ∈ s, p^j ≤ B / 2 := by
      intro j hj
      apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
      calc
        p^j*2 ≤ p^j*p := by gcongr
        _ = p^(j+1) := (zpow_add_one₀ hp0.ne' j).symm
        _ ≤ p^a := zpow_le_zpow_right₀ hp1 (by have := ha j hj; omega)
        _ ≤ _ := hmax
    rw [Finset.sum_insert (fun h => (ha a h).false)]
    linarith [ih (by positivity : 0 ≤ B / 2) h']

theorem Pattern.step_error {F : Jumps R} {p A δ : ℝ} {v : R} (h : F.Pattern p A v)
    (hp : 5 ≤ p) (hA : A ∈ Set.Icc (1 : ℝ) 2) (hd : 0 ≤ δ)
    {K L : ℕ} (hLK : L ≤ K) :
    discrepancy (10*p^2) (F.truncated p K v).step ((F.coarsen δ).truncated p L v).step ≤
      20*p^2*F.loc.card*δ + cut p L := by
  have hp' : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hA0 : 0 < A := by linarith [hA.1]
  let T := (tiles L).filter (fun j : ℤ => p^j ≤ 10*p^2)
  let E (j : ℤ) (x : ℝ) := Set.Icc (p^j*x) (p^j*(x+δ))
  let U (j : ℤ) := ⋃ x ∈ F.loc, E j x
  have hsub : bad (10*p^2) (F.truncated p K v).step ((F.coarsen δ).truncated p L v).step ⊆
      (⋃ j ∈ T, U j) ∪ Set.Icc 0 (cut p L) := by
    intro t ht
    by_cases hcut : t ≤ cut p L
    · exact Or.inr ⟨ht.1.1,hcut⟩
    have hct : cut p L ≤ t := le_of_not_ge hcut
    have hct' : cut p K ≤ t := by
      refine le_trans ?_ hct
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hp'.le (by omega))
    obtain ⟨j,hj,hj',htj⟩ := tile_witness hp hA hct ht.1.2
    have hjK : j ∈ tiles K := by
      rw [tiles,Finset.mem_Ico] at hj ⊢
      omega
    have hne := ht.2
    rw [h.on_tile hp' hA0 hjK hct' htj,
        (h.coarsen δ).on_tile hp' hA0 hj hct htj] at hne
    obtain ⟨x,hx,hx₁,hx₂⟩ := F.coarsen_cover δ
      (show F.step (t / p^j) ≠ (F.coarsen δ).step (t / p^j) by
        intro he; rw [he] at hne; exact hne rfl)
    left
    refine Set.mem_biUnion (show j ∈ T from Finset.mem_filter.mpr ⟨hj,hj'⟩)
      (Set.mem_biUnion hx ?_)
    exact ⟨(le_div_iff₀' (by positivity : 0 < p^j)).mp hx₁,
      (div_le_iff₀' (by positivity : 0 < p^j)).mp hx₂⟩
  have hfin : volume (⋃ j ∈ T, U j) < ⊤ := by
    apply measure_biUnion_lt_top T.finite_toSet
    intro j _
    exact measure_biUnion_lt_top F.loc.finite_toSet (fun _ _ => measure_Icc_lt_top)
  refine (measureReal_mono hsub (measure_union_lt_top hfin measure_Icc_lt_top).ne).trans ?_
  refine (measureReal_union_le _ _).trans (add_le_add ?_ ?_)
  · refine (measureReal_biUnion_finset_le T U).trans ?_
    calc
      _ ≤ ∑ j ∈ T, (p^j*F.loc.card*δ) := by
        refine Finset.sum_le_sum ?_
        intro j _
        refine (measureReal_biUnion_finset_le F.loc (E j)).trans ?_
        have hv (x : ℝ) : volume.real (E j x) = p^j*δ := by
          unfold E
          rw [Real.volume_real_Icc_of_le (by gcongr; linarith)]
          ring
        simp only [hv, Finset.sum_const, nsmul_eq_mul]
        exact le_of_eq (by ring)
      _ = (∑ j ∈ T, p^j)*F.loc.card*δ := by rw [Finset.sum_mul, Finset.sum_mul]
      _ ≤ 20*p^2*F.loc.card*δ := by
        have hsum := tile_sum (show 2 ≤ p by linarith) T
          (show 0 ≤ 10*p^2 by positivity) (fun _ hj => (Finset.mem_filter.mp hj).2)
        gcongr
        linarith
  · rw [Real.volume_real_Icc_of_le (by unfold cut; positivity), sub_zero]

/-- The decreasing-precision conclusion with the coarsened fundamental data displayed
explicitly. In this finite model the base interval is already free of endpoint jumps. -/
theorem Pattern.decrease {F : Jumps R} {p A : ℝ} {v a : R} (h : F.Pattern p A v)
    (hp : 5 ≤ p) (hA : A ∈ Set.Icc (1 : ℝ) 2)
    {K k : ℕ} (hK : 1 ≤ K) (hm : F.loc.card ≤ K^5) (hm0 : 1 ≤ F.loc.card)
    (hlo : 30 * Real.logb p K + 20 ≤ k) (hhi : 16*k ≤ K)
    (hbase : discrepancy (10*p^2) ((F.truncated p K v).conv (F.truncated p K v))
         (fun _ => a) ≤ 1 / p^K) :
    let H := (F.coarsen (1 / p^k)).truncated p (k/2) v
    discrepancy (10*p^2) (H.conv H) (fun _ => a) ≤ 1 / p^(k/2) := by
  have hp0 : 0 < p := by linarith
  dsimp only
  refine transfer_precision hp hK hm hm0 hlo hhi (truncated_card ..) ?_ hbase ?_
  · refine (truncated_card ..).trans ?_
    have hc := Finset.card_le_card (F.coarsen_sub (1 / p^k))
    gcongr; omega
  · exact h.step_error hp hA (by positivity) (by omega)

end DigitChanges.Jumps
