import DigitChanges.Local

/-! Grouping finite weighted locations into consecutive clusters. -/

noncomputable section
open MeasureTheory
namespace DigitChanges.Jumps
variable {R ι : Type*} [CommRing R]

def total (F : Jumps R) : R := ∑ x ∈ F.loc, F.weight x

def fiberWeight (s : Finset ι) (f : ι → ℝ) (w : ι → R) (x : ℝ) : R :=
  ∑ i ∈ s with f i = x, w i

open Classical in
/-- Push weights forward, combine coincident jumps and remove zero weights. -/
def collect (s : Finset ι) (f : ι → ℝ) (w : ι → R) (hn : ∀ i ∈ s, 0 ≤ f i) : Jumps R where
  loc := (s.image f).filter (fun x => fiberWeight s f w x ≠ 0)
  weight := fiberWeight s f w
  nonneg x hx := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hx).1
    exact hn i hi

variable {s : Finset ι} {f : ι → ℝ} {w : ι → R} {hn : ∀ i ∈ s, 0 ≤ f i}

theorem mem_collect {x : ℝ} :
    x ∈ (collect s f w hn).loc ↔ x ∈ s.image f ∧ fiberWeight s f w x ≠ 0 := by
  classical
  exact Finset.mem_filter

theorem card_collect : (collect s f w hn).loc.card ≤ s.card :=
  by classical exact (Finset.card_filter_le _ _).trans Finset.card_image_le

theorem step_collect (t : ℝ) :
    (collect s f w hn).step t = ∑ i ∈ s, if f i ≤ t then w i else 0 := by
  classical
  have hmap : ∀ i ∈ s, f i ∈ s.image f := fun i hi => Finset.mem_image_of_mem f hi
  rw [← Finset.sum_fiberwise_of_maps_to hmap (fun i => if f i ≤ t then w i else 0)]
  unfold step collect
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl ?_
  intro x hx
  have hsum :
      (∑ i ∈ s with f i = x, if f i ≤ t then w i else 0) =
        if x ≤ t then fiberWeight s f w x else 0 := by
    rw [fiberWeight]
    split
    · rename_i h
      exact Finset.sum_congr rfl (fun i hi =>
        ite_eq_left ((Finset.mem_filter.mp hi).2.trans_le h))
    · rename_i h
      exact Finset.sum_eq_zero (fun i hi => ite_eq_right
        (fun h' => h ((Finset.mem_filter.mp hi).2.symm.trans_le h')))
  rw [hsum]
  by_cases hw : fiberWeight s f w x = 0 <;> simp [hw]

theorem total_collect : (collect s f w hn).total = ∑ i ∈ s, w i := by
  classical
  have hmap : ∀ i ∈ s, f i ∈ s.image f := fun i hi => Finset.mem_image_of_mem f hi
  rw [← Finset.sum_fiberwise_of_maps_to hmap w]
  unfold total collect
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl ?_
  intro x hx
  change (if fiberWeight s f w x ≠ 0 then fiberWeight s f w x else 0) = fiberWeight s f w x
  split <;> simp_all

variable (F : Jumps R) (δ : ℝ)

/-- A cluster starts precisely when there is no preceding jump within the threshold. -/
def start (z : ℝ) : Prop := ∀ y ∈ F.loc, y < z → y + δ < z

open Classical in
def startsBefore (x : ℝ) : Finset ℝ :=
  F.loc.filter (fun z => z ≤ x ∧ F.start δ z)

omit [CommRing R] in
theorem mem_startsBefore {x z : ℝ} :
    z ∈ F.startsBefore δ x ↔ z ∈ F.loc ∧ z ≤ x ∧ F.start δ z := by
  classical
  exact Finset.mem_filter

omit [CommRing R] in
theorem nonempty_startsBefore {x : ℝ} (hx : x ∈ F.loc) :
    (F.startsBefore δ x).Nonempty := by
  let z := F.loc.min' ⟨x,hx⟩
  refine ⟨z, (F.mem_startsBefore δ).mpr ⟨F.loc.min'_mem _, F.loc.min'_le x hx, ?_⟩⟩
  intro y hy h
  exact (h.not_ge (F.loc.min'_le y hy)).elim

/-- First point of the cluster containing x. -/
def anchor (x : ℝ) : ℝ :=
  if h : x ∈ F.loc then (F.startsBefore δ x).max' (F.nonempty_startsBefore δ h) else x

omit [CommRing R] in
theorem anchor_spec {x : ℝ} (hx : x ∈ F.loc) :
    F.anchor δ x ∈ F.loc ∧ F.anchor δ x ≤ x ∧ F.start δ (F.anchor δ x) := by
  rw [anchor, dite_eq_left hx]
  exact (F.mem_startsBefore δ).mp (Finset.max'_mem _ _)

omit [CommRing R] in
theorem le_anchor {x z : ℝ} (hx : x ∈ F.loc) (hz : z ∈ F.loc)
    (hle : z ≤ x) (hs : F.start δ z) : z ≤ F.anchor δ x := by
  rw [anchor, dite_eq_left hx]
  exact Finset.le_max' _ z ((F.mem_startsBefore δ).mpr ⟨hz,hle,hs⟩)

def coarsen : Jumps R :=
  collect F.loc (F.anchor δ) F.weight
    (fun _ hx => F.nonneg _ (F.anchor_spec δ hx).1)

theorem coarsen_sub : (F.coarsen δ).loc ⊆ F.loc := by
  intro z hz
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp (mem_collect.mp hz).1
  exact (F.anchor_spec δ hx).1

theorem coarsen_total : (F.coarsen δ).total = F.total :=
  total_collect

theorem coarsen_sep {x y : ℝ} (hx : x ∈ (F.coarsen δ).loc)
    (hy : y ∈ (F.coarsen δ).loc) (hxy : x < y) : x + δ < y := by
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp (mem_collect.mp hy).1
  exact (F.anchor_spec δ hz).2.2 x (F.coarsen_sub δ hx) hxy

/-- It suffices to cover a threshold-length interval from every original jump. -/
theorem coarsen_cover {t : ℝ} (h : F.step t ≠ (F.coarsen δ).step t) :
    ∃ y ∈ F.loc, t ∈ Set.Icc y (y + δ) := by
  by_contra! hn
  apply h
  rw [coarsen, step_collect, step]
  refine Finset.sum_congr rfl ?_
  intro x hx
  by_cases hxt : x ≤ t
  · rw [ite_eq_left hxt, ite_eq_left ((F.anchor_spec δ hx).2.1.trans hxt)]
  have hn' : (F.loc.filter (fun z => t < z)).Nonempty :=
    ⟨x, Finset.mem_filter.mpr ⟨hx,lt_of_not_ge hxt⟩⟩
  let z := (F.loc.filter (fun z => t < z)).min' hn'
  have hz := Finset.mem_filter.mp (Finset.min'_mem _ hn')
  have hs : F.start δ z := by
    intro y hy hyz
    have hyt : y ≤ t := le_of_not_gt (fun h' =>
      hyz.not_ge (Finset.min'_le _ y (Finset.mem_filter.mpr ⟨hy,h'⟩)))
    exact lt_trans (lt_of_not_ge (fun h' => hn y hy ⟨hyt,h'⟩)) hz.2
  have hzx : z ≤ x := Finset.min'_le _ x (Finset.mem_filter.mpr ⟨hx,lt_of_not_ge hxt⟩)
  rw [ite_eq_right hxt, ite_eq_right
    ((hz.2.trans_le (F.le_anchor δ hx hz.1 hzx hs)).not_ge)]

end DigitChanges.Jumps
