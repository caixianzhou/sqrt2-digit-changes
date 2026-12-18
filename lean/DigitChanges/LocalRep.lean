import DigitChanges.LocalCluster

/-! Active representatives valid at all smaller thresholds. -/

noncomputable section
namespace DigitChanges.Jumps
variable {R : Type*} (F : Jumps R) {x y δ ε : ℝ}

/-- The block containing x. -/
def block (δ x : ℝ) := F.loc.filter (fun y => F.anchor δ y = F.anchor δ x)

theorem mem_block : y ∈ F.block δ x ↔ y ∈ F.loc ∧ F.anchor δ y = F.anchor δ x :=
  Finset.mem_filter

theorem anchor_monotone (hx : x ∈ F.loc) (hy : y ∈ F.loc) (hxy : x ≤ y) :
    F.anchor δ x ≤ F.anchor δ y := by
  obtain ⟨ha,hle,hs⟩ := F.anchor_spec δ hx
  exact F.le_anchor δ hy ha (hle.trans hxy) hs

theorem anchor_comp (hx : x ∈ F.loc) (h : ε ≤ δ) :
    F.anchor δ (F.anchor ε x) = F.anchor δ x := by
  obtain ⟨ha,hle,hs⟩ := F.anchor_spec δ hx
  obtain ⟨hb,hb',_⟩ := F.anchor_spec ε hx
  have hs' : F.start ε (F.anchor δ x) := by
    intro y hy hya
    exact lt_of_le_of_lt (add_le_add_right h y) (hs y hy hya)
  exact le_antisymm (F.anchor_monotone hb hx hb')
    (F.le_anchor δ hb ha (F.le_anchor ε hx ha hle hs') hs)

theorem block_subset (hx : x ∈ F.loc) (h : ε ≤ δ) : F.block ε x ⊆ F.block δ x := by
  intro y hy
  obtain ⟨hy,e⟩ := F.mem_block.mp hy
  exact F.mem_block.mpr ⟨hy, by rw [← F.anchor_comp hx h, ← F.anchor_comp hy h, e]⟩

theorem anchor_eq_of_near (hx : x ∈ F.loc) (hy : y ∈ F.loc)
    (hne : |x-y| ≤ δ) : F.anchor δ x = F.anchor δ y := by
  have aux : ∀ a ∈ F.loc, ∀ b ∈ F.loc, b ≤ a + δ → F.anchor δ b ≤ F.anchor δ a := by
    intro a ha b hb h
    obtain ⟨hz,hz',hstart⟩ := F.anchor_spec δ hb
    have hz'' : F.anchor δ b ≤ a :=
      le_of_not_gt (fun h' => (hstart a ha h').not_ge (hz'.trans h))
    exact F.le_anchor δ ha hz hz'' hstart
  rw [abs_le] at hne
  exact le_antisymm (aux y hy x hx (by linarith)) (aux x hx y hy (by linarith))

variable [CommRing R]

/-- A union of blocks, each of weight zero at a possibly different scale,
has weight zero. Choose a coarsest block and remove it, using nesting. -/
theorem sum_zero_of_block_cover (s : Finset ℝ) (hs : s ⊆ F.loc)
    (hz : ∀ x ∈ s, ∃ d : ℝ, F.block d x ⊆ s ∧ ∑ y ∈ F.block d x, F.weight y = 0) :
    ∑ x ∈ s, F.weight x = 0 := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h : s.Nonempty
    · choose! d hsub hzero using hz
      obtain ⟨x,hx,hmax⟩ := s.exists_max_image d h
      let B := F.block (d x) x
      have hxB : x ∈ B := F.mem_block.mpr ⟨hs hx,rfl⟩
      have hB : s \ B ⊂ s :=
        ⟨Finset.sdiff_subset, fun h' => (Finset.mem_sdiff.mp (h' hx)).2 hxB⟩
      have he : ∑ z ∈ s \ B, F.weight z = 0 := by
        refine ih _ hB (Finset.sdiff_subset.trans hs) ?_
        intro z hz'
        obtain ⟨hzs,hzB⟩ := Finset.mem_sdiff.mp hz'
        refine ⟨d z, ?_, hzero z hzs⟩
        intro y hy
        refine Finset.mem_sdiff.mpr ⟨hsub z hzs hy, ?_⟩
        intro hyB
        have he₁ := (F.mem_block.mp (F.block_subset (hs hzs) (hmax z hzs) hy)).2
        exact hzB (F.mem_block.mpr ⟨hs hzs,he₁.symm.trans (F.mem_block.mp hyB).2⟩)
      rw [← Finset.sum_sdiff (hsub x hx), hzero x hx, add_zero]
      exact he
    · simp [Finset.not_nonempty_iff_eq_empty.mp h]

/-- In every nonzero cluster some original jump survives in a nonzero block
at every finer threshold. -/
theorem representative {a : ℝ} (ha : a ∈ (F.coarsen δ).loc) :
    ∃ x ∈ F.loc, F.anchor δ x = a ∧
      ∀ ε ≤ δ, ∑ y ∈ F.block ε x, F.weight y ≠ 0 := by
  classical
  by_contra! hn
  apply (mem_collect.mp ha).2
  refine F.sum_zero_of_block_cover _ (Finset.filter_subset _ _) ?_
  intro x hx
  obtain ⟨hx,he⟩ := Finset.mem_filter.mp hx
  obtain ⟨ε,hε,hz⟩ := hn x hx he
  refine ⟨ε,?_,hz⟩
  intro y hy
  obtain ⟨hy',e⟩ := F.mem_block.mp (F.block_subset hx hε hy)
  exact Finset.mem_filter.mpr ⟨hy', e.trans he⟩

theorem representatives (δ : ℝ) :
    ∃ X : Finset ℝ, X ⊆ F.loc ∧ X.card = (F.coarsen δ).loc.card ∧
      (∀ x ∈ X, ∀ y ∈ X, x ≠ y → δ < |x-y|) ∧
      ∀ x ∈ X, ∀ ε ≤ δ, ∑ y ∈ F.block ε x, F.weight y ≠ 0 := by
  classical
  choose! f hf he hn using (fun a (ha : a ∈ (F.coarsen δ).loc) => F.representative ha)
  refine ⟨(F.coarsen δ).loc.image f, ?_, Finset.card_image_of_injOn ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    exact hf a ha
  · intro a ha b hb h
    exact (he a ha).symm.trans ((congrArg (F.anchor δ) h).trans (he b hb))
  · intro x hx y hy hxy
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
    by_contra! h
    have he' := F.anchor_eq_of_near (hf a ha) (hf b hb) h
    rw [he a ha,he b hb] at he'
    exact hxy (congrArg f he')
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    exact hn a ha

end DigitChanges.Jumps
