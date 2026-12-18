import DigitChanges.LocalRep

/-!
Recovering the endpoints of an active cluster from its anchor. All
arguments are finite. The two test intervals on opposite sides of the
cluster have different step values.
-/
noncomputable section
namespace DigitChanges.Jumps
open Finset

variable {R : Type*} [CommRing R] {F : Jumps R} {δ x z : ℝ}

omit [CommRing R] in
theorem anchor_le_span (hδ : 0 ≤ δ) (hx : x ∈ F.loc) :
    x ≤ F.anchor δ x + (F.loc.card:ℝ) * δ := by
  let rank := fun y : ℝ => (F.loc.filter (fun t => t < y)).card
  suffices h : ∀ y ∈ F.loc, y ≤ F.anchor δ y + (rank y:ℝ) * δ by
    have hx' := h x hx
    have hr : rank x ≤ F.loc.card := card_filter_le _ _
    exact hx'.trans (add_le_add_right (mul_le_mul_of_nonneg_right
      (show (rank x:ℝ) ≤ F.loc.card by exact_mod_cast hr) hδ) _)
  intro y
  induction y using WellFounded.induction (measure rank).wf with
  | h y ih =>
    intro hy
    by_cases hs : F.start δ y
    · exact (F.le_anchor δ hy hy le_rfl hs).trans (le_add_of_nonneg_right (by positivity))
    unfold start at hs
    push Not at hs
    obtain ⟨z,hz,hzy,hgap⟩ := hs
    have hr : rank z < rank y := by
      apply card_lt_card
      constructor
      · intro u hu
        obtain ⟨hu',hlt⟩ := mem_filter.mp hu
        exact mem_filter.mpr ⟨hu',hlt.trans hzy⟩
      · intro h
        exact (lt_irrefl z) (mem_filter.mp (h (mem_filter.mpr ⟨hz,hzy⟩))).2
    have hr' : (rank z:ℝ) + 1 ≤ rank y := by exact_mod_cast hr
    have hh := ih z hr hz
    have ha : F.anchor δ z ≤ F.anchor δ y := F.anchor_monotone hz hy hzy.le
    linarith only [hh,hgap,ha,mul_le_mul_of_nonneg_right hr' hδ]

/-- An active anchor is a start location and anchors itself. -/
theorem active_anchor (hx : x ∈ (F.coarsen δ).loc) :
    x ∈ F.loc ∧ F.start δ x ∧ F.anchor δ x = x := by
  obtain ⟨y,hy,rfl⟩ := mem_image.mp (mem_collect.mp hx).1
  obtain ⟨ha,_,hs⟩ := F.anchor_spec δ hy
  exact ⟨ha, hs, le_antisymm (F.anchor_spec δ ha).2.1 (F.le_anchor δ ha ha le_rfl hs)⟩

def endOf (F : Jumps R) (δ x : ℝ) : ℝ :=
  if h : (F.loc.filter (fun y => F.anchor δ y = x)).Nonempty then
    (F.loc.filter (fun y => F.anchor δ y = x)).max' h
  else x

theorem endOf_spec (hx : x ∈ (F.coarsen δ).loc) :
    F.endOf δ x ∈ F.loc ∧ F.anchor δ (F.endOf δ x) = x ∧ x ≤ F.endOf δ x ∧
    ∀ y ∈ F.loc, F.anchor δ y = x → y ≤ F.endOf δ x := by
  have h := active_anchor hx
  have hn : (F.loc.filter (fun y => F.anchor δ y = x)).Nonempty :=
    ⟨x,mem_filter.mpr ⟨h.1,h.2.2⟩⟩
  rw [endOf,dite_eq_left hn]
  have he := mem_filter.mp (max'_mem _ hn)
  exact ⟨he.1,he.2,le_max' (F.loc.filter (fun y => F.anchor δ y = x)) _ (mem_filter.mpr ⟨h.1,h.2.2⟩),
    fun y hy heq => le_max' (F.loc.filter (fun y => F.anchor δ y = x)) _ (mem_filter.mpr ⟨hy,heq⟩)⟩

theorem endOf_span (hδ : 0 ≤ δ) (hx : x ∈ (F.coarsen δ).loc) :
    F.endOf δ x ≤ x + (F.loc.card:ℝ) * δ := by
  obtain ⟨he,he',_⟩ := endOf_spec hx
  simpa [he'] using anchor_le_span hδ he

theorem endOf_gap {y : ℝ} (hx : x ∈ (F.coarsen δ).loc)
    (hy : y ∈ F.loc) (h : F.endOf δ x < y) : F.endOf δ x + δ < y := by
  obtain ⟨he,he',_,hmax⟩ := endOf_spec hx
  have hlt : F.endOf δ x < F.anchor δ y := by
    by_contra! hle
    have hs := (F.anchor_spec δ hy).2.2
    have hm := F.le_anchor δ he (F.anchor_spec δ hy).1 hle hs
    have hm' : F.anchor δ (F.endOf δ x) ≤ F.anchor δ y := F.anchor_monotone he hy h.le
    exact h.not_ge (hmax y hy ((le_antisymm hm hm').trans he'))
  exact ((F.anchor_spec δ hy).2.2 _ he hlt).trans_le (F.anchor_spec δ hy).2.1

theorem endOf_sep {y : ℝ} (hx : x ∈ (F.coarsen δ).loc)
    (hy : y ∈ (F.coarsen δ).loc) (hxy : x < y) : F.endOf δ x + δ < y := by
  obtain ⟨he,he',_⟩ := endOf_spec hx
  obtain ⟨hy',_,ha⟩ := active_anchor hy
  apply endOf_gap hx hy'
  by_contra! h
  have hm : F.anchor δ y ≤ F.anchor δ (F.endOf δ x) := F.anchor_monotone hy' he h
  rw [ha,he'] at hm
  exact hxy.not_ge hm

theorem active_interval {a b : ℝ} (hx : x ∈ (F.coarsen δ).loc) (hz : z ∈ F.loc)
    (ha : a ∈ Set.Ioo (x - δ/3) x)
    (hb : b ∈ Set.Ioo (F.endOf δ x) (F.endOf δ x + δ/3)) :
    a < z ∧ z ≤ b ↔ F.anchor δ z = x := by
  obtain ⟨he,he',hle,hmax⟩ := endOf_spec hx
  obtain ⟨hx',hs,hx''⟩ := active_anchor hx
  constructor
  · rintro ⟨haz,hzb⟩
    have hl : x ≤ z := by
      by_contra! hn
      linarith [hs z hz hn,ha.1,ha.2]
    have hu : z ≤ F.endOf δ x := by
      by_contra! hn
      linarith [endOf_gap hx hz hn,hb.1,hb.2]
    have hm : F.anchor δ x ≤ F.anchor δ z := F.anchor_monotone hx' hz hl
    have hm' : F.anchor δ z ≤ F.anchor δ (F.endOf δ x) := F.anchor_monotone hz he hu
    rw [hx''] at hm
    rw [he'] at hm'
    exact le_antisymm hm' hm
  · intro h
    have hle' := (F.anchor_spec δ hz).2.1
    rw [h] at hle'
    exact ⟨ha.2.trans_le hle',(hmax z hz h).trans hb.1.le⟩

theorem active_change {a b : ℝ} (hx : x ∈ (F.coarsen δ).loc)
    (ha : a ∈ Set.Ioo (x - δ/3) x)
    (hb : b ∈ Set.Ioo (F.endOf δ x) (F.endOf δ x + δ/3)) :
    F.step b ≠ F.step a := by
  have hlt := ha.2.trans ((endOf_spec hx).2.2.1.trans_lt hb.1)
  have he : F.step b - F.step a = fiberWeight F.loc (F.anchor δ) F.weight x := by
    rw [step,step,← sum_sub_distrib,fiberWeight,sum_filter]
    apply sum_congr rfl
    intro z hz
    simp only [← active_interval hx hz ha hb]
    by_cases h : z ≤ a
    · simp [h,h.trans hlt.le,not_lt.mpr h]
    · simp [h,lt_of_not_ge h]
  exact fun h => (mem_collect.mp hx).2 (he.symm.trans (sub_eq_zero.mpr h))

end DigitChanges.Jumps
