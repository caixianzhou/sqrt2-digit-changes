import DigitChanges.TransferScale
import DigitChanges.LocalCoarse

/-!
Select the fundamental interval straight from the scaled signal. Avoid
the two endpoint neighborhoods of every jump and the exceptional set of
the dilation relation. Consequently no artificial jump is needed in the
chosen open interval, and the resulting pattern is balanced.
-/
noncomputable section
namespace DigitChanges.Jumps
open MeasureTheory Finset
variable {R : Type*} [CommRing R] {p A δ ω : ℝ} {f : Jumps R}

def fundamental (f : Jumps R) (p A : ℝ) : Jumps R where
  loc := f.loc.filter (fun x => A < x ∧ x < p*A)
  weight := f.weight
  nonneg x hx := f.nonneg x (mem_filter.mp hx).1

omit [CommRing R] in
theorem fundamental_card : (f.fundamental p A).loc.card ≤ f.loc.card :=
  card_filter_le _ _

theorem fundamental_step {x : ℝ} (hx : x ∈ Set.Ico A (p*A)) :
    f.step A + (f.fundamental p A).step x = f.step x := by
  simp only [fundamental,step,sum_filter,← sum_add_distrib]
  refine sum_congr rfl ?_
  intro y _
  by_cases h : y ≤ A
  · simp [h,h.trans hx.1,not_lt.mpr h]
  · by_cases h' : y ≤ x
    · simp [h,h',lt_of_not_ge h,h'.trans_lt hx.2]
    · simp [h,h']

structure Safe (f : Jumps R) (p A δ : ℝ) : Prop where
  hA : A ∈ Set.Icc (1:ℝ) 2
  avoid : ∀ x ∈ f.loc, A ∉ Set.Icc (x-δ) (x+δ) ∧ A ∉ Set.Icc (x/p-δ) (x/p+δ)
  end_eq : f.step (p*A) = -f.step A

theorem safe_exists (hp : 5 ≤ p) (hδ : 0 < δ)
    (hd : discrepancy (10*p^2) (fun t => f.step (p*t)) (fun t => -f.step t) ≤ ω)
    (hsmall : (f.loc.card:ℝ) * (4*δ) + ω < 1) :
    ∃ A, f.Safe p A δ := by
  let X := bad (10*p^2) (fun t => f.step (p*t)) (fun t => -f.step t)
  let E := fun x : ℝ => Set.Icc (x-δ) (x+δ) ∪ Set.Icc (x/p-δ) (x/p+δ)
  have hX : volume X < ⊤ := bad_finite _ _ _
  have hE : volume (⋃ x ∈ f.loc, E x) < ⊤ :=
    measure_biUnion_lt_top f.loc.finite_toSet (fun _ _ =>
      measure_union_lt_top measure_Icc_lt_top measure_Icc_lt_top)
  have hvol (x : ℝ) : volume.real (E x) ≤ 4*δ := by
    refine (measureReal_union_le _ _).trans ?_
    rw [Real.volume_real_Icc_of_le (by linarith),Real.volume_real_Icc_of_le (by linarith)]
    linarith
  have hlt : volume.real ((⋃ x ∈ f.loc, E x) ∪ X) < 1 := by
    refine lt_of_le_of_lt ((measureReal_union_le _ _).trans (add_le_add ?_ hd)) hsmall
    refine (measureReal_biUnion_finset_le f.loc E).trans ?_
    exact (sum_le_sum (fun x _ => hvol x)).trans (by simp)
  have hn : ¬Set.Icc (1:ℝ) 2 ⊆ (⋃ x ∈ f.loc, E x) ∪ X := by
    intro hs
    have hh := (measureReal_mono hs (measure_union_lt_top hE hX).ne).trans_lt hlt
    rw [Real.volume_real_Icc_of_le (by norm_num)] at hh
    norm_num at hh
  obtain ⟨A,hA,hout⟩ := Set.not_subset.mp hn
  refine ⟨A,hA,?_,?_⟩
  · intro x hx
    have hnot : A ∉ E x := fun h => hout (Or.inl (Set.mem_biUnion hx h))
    exact not_or.mp hnot
  · by_contra h
    exact hout (Or.inr (show A ∈ X from ⟨⟨by linarith [hA.1],by nlinarith [hA.2]⟩,h⟩))

theorem Safe.clear (h : f.Safe p A δ) (hp : 1 ≤ p) (hδ : 0 < δ) :
    ∀ x ∈ (f.fundamental p A).loc, A+δ ≤ x ∧ x+δ ≤ p*A := by
  intro x hx
  obtain ⟨hx',h1,h2⟩ := mem_filter.mp hx
  have hp0 := zero_lt_one.trans_le hp
  obtain ⟨ha,hb⟩ := h.avoid x hx'
  constructor
  · by_contra! hn
    exact ha ⟨by linarith,by linarith⟩
  · have h3 : x/p < A := (div_lt_iff₀' hp0).mpr h2
    have h4 : x/p + δ ≤ A := by
      by_contra! hn
      exact hb ⟨by linarith,hn.le⟩
    have h5 := mul_le_mul_of_nonneg_left h4 hp0.le
    rw [mul_add,mul_div_cancel₀ _ hp0.ne'] at h5
    exact le_trans (add_le_add_right (le_mul_of_one_le_left hδ.le hp) _) h5

theorem Safe.pattern (h : f.Safe p A δ) (hp : 1 ≤ p) (hδ : 0 < δ) :
    (f.fundamental p A).Pattern p A (f.step A) := by
  refine ⟨fun _ hx => (mem_filter.mp hx).2,?_⟩
  have hA : 0 ≤ A := zero_le_one.trans h.hA.1
  have hA' := le_mul_of_one_le_left hA hp
  have hp0 := zero_lt_one.trans_le hp
  rw [← h.end_eq]
  simp only [fundamental,step,total,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro x hx
  have hne : x ≠ p*A := by
    rintro rfl
    have he := (h.avoid (p*A) hx).2
    rw [mul_div_cancel_left₀ _ hp0.ne'] at he
    exact he ⟨by linarith,by linarith⟩
  by_cases h1 : x ≤ A
  · simp [h1,h1.trans hA',not_lt.mpr h1]
  · simp [h1,lt_of_not_ge h1,le_iff_lt_or_eq,hne]

end DigitChanges.Jumps
