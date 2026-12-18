import DigitChanges.LocalMass

/-! Ordered block endpoints, separation, and the small block of a good representative. -/

noncomputable section
namespace DigitChanges.Jumps
variable {R : Type*} (F : Jumps R) {δ x y : ℝ}

theorem mem_self_block (hx : x ∈ F.loc) : x ∈ F.block δ x := F.mem_block.mpr ⟨hx,rfl⟩

def last (δ x : ℝ) : ℝ :=
  if h : x ∈ F.loc then (F.block δ x).max' ⟨x,F.mem_self_block h⟩ else x

theorem last_mem (hx : x ∈ F.loc) : F.last δ x ∈ F.block δ x := by
  rw [last,dite_eq_left hx]
  exact Finset.max'_mem _ _

theorem le_last (hy : y ∈ F.block δ x) (hx : x ∈ F.loc) : y ≤ F.last δ x := by
  rw [last,dite_eq_left hx]
  exact Finset.le_max' _ _ hy

theorem block_cross (hx : x ∈ F.loc) (hy : y ∈ F.loc)
    (he : F.anchor δ x = F.anchor δ y) {t : ℝ}
    (hxt : x ≤ t) (hty : t < y) :
    ∃ u ∈ F.loc, ∃ v ∈ F.loc, u ≤ t ∧ t < v ∧ v ≤ u + δ := by
  have hn : (F.loc.filter (fun v => t < v)).Nonempty :=
    ⟨y,Finset.mem_filter.mpr ⟨hy,hty⟩⟩
  let v := (F.loc.filter (fun v => t < v)).min' hn
  obtain ⟨hv,hv'⟩ := Finset.mem_filter.mp (Finset.min'_mem _ hn)
  have hvy : v ≤ y := Finset.min'_le _ y (Finset.mem_filter.mpr ⟨hy,hty⟩)
  have hns : ¬ F.start δ v := by
    intro h
    have hle := F.le_anchor δ hy hv hvy h
    rw [← he] at hle
    exact hv'.not_ge (hle.trans ((F.anchor_spec δ hx).2.1.trans hxt))
  unfold start at hns
  push Not at hns
  obtain ⟨u,hu,huv,hd⟩ := hns
  exact ⟨u,hu,v,hv,le_of_not_gt (fun h' =>
    huv.not_ge (Finset.min'_le _ u (Finset.mem_filter.mpr ⟨hu,h'⟩))), hv',hd⟩

variable [CommRing R]

theorem active_start (hx : x ∈ (F.coarsen δ).loc) : F.start δ x := by
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp (mem_collect.mp hx).1
  exact (F.anchor_spec δ hz).2.2

theorem active_fixed (hx : x ∈ (F.coarsen δ).loc) : F.anchor δ x = x := by
  have hx' := F.coarsen_sub δ hx
  exact le_antisymm (F.anchor_spec δ hx').2.1 (F.le_anchor δ hx' hx' le_rfl (F.active_start hx))

theorem active_weight (hx : x ∈ (F.coarsen δ).loc) :
    ∑ z ∈ F.block δ x, F.weight z ≠ 0 := by
  rw [block,F.active_fixed hx]
  exact (mem_collect.mp hx).2

theorem block_bounds (hx : x ∈ (F.coarsen δ).loc) (hy : y ∈ F.block δ x) :
    x ≤ y ∧ y ≤ F.last δ x := by
  refine ⟨?_, F.le_last hy (F.coarsen_sub δ hx)⟩
  have he := (F.mem_block.mp hy).2
  rw [F.active_fixed hx] at he
  exact he ▸ (F.anchor_spec δ (F.mem_block.mp hy).1).2.1

theorem block_sep (hx : x ∈ (F.coarsen δ).loc) (hy : y ∈ (F.coarsen δ).loc)
    (hlt : x < y) : F.last δ x + δ < y := by
  obtain ⟨hz,he⟩ := F.mem_block.mp (F.last_mem (δ := δ) (F.coarsen_sub δ hx))
  apply F.active_start hy _ hz
  by_contra! h
  have hle := F.anchor_monotone (δ := δ) (F.coarsen_sub δ hy) hz h
  rw [he,F.active_fixed hx,F.active_fixed hy] at hle
  exact hlt.not_ge hle

theorem within_block (hx : x ∈ (F.coarsen δ).loc) (hy : y ∈ F.loc)
    (hl : x - δ ≤ y) (hu : y ≤ F.last δ x + δ) : y ∈ F.block δ x := by
  obtain ⟨hz,he⟩ := F.mem_block.mp (F.last_mem (δ := δ) (F.coarsen_sub δ hx))
  have hx' := F.coarsen_sub δ hx
  have he' := (F.block_bounds hx (F.last_mem hx')).1
  refine F.mem_block.mpr ⟨hy,?_⟩
  rcases le_total y x with h|h
  · exact F.anchor_eq_of_near hy hx' (abs_le.mpr ⟨by linarith, by linarith⟩)
  rcases le_total y (F.last δ x) with h'|h'
  · exact le_antisymm ((F.anchor_monotone hy hz h').trans he.le) (F.anchor_monotone hx' hy h)
  · exact (F.anchor_eq_of_near hy hz (abs_le.mpr ⟨by linarith, by linarith⟩)).trans he

theorem Pattern.small_block {F : Jumps R} {A p : ℝ} {v : R} {r k : ℕ}
    (_h : F.Pattern p A v) (hp : 5 ≤ p) (_hA : A ∈ Set.Icc (1 : ℝ) 2)
    (hx : x ∈ F.loc) (hgood : ∀ z ∈ F.wide p, ¬ obstructs p k z (x,r))
    (hy : y ∈ F.block ((1/p^r)*(1/p^k)/10) x) : |y-x| < (1/p^r)*(1/p^k)/20 := by
  have hp0 : 0 < p := by linarith
  let d := (1/p^r)*(1/p^k)
  have hd : 0 < d := by unfold d; positivity
  have hp' : 1 ≤ p := by linarith
  have hub : d ≤ 20*p*(1/p^r) := by
    unfold d
    rw [mul_comm]
    gcongr
    calc
      1/p^k ≤ 1 := by rw [div_le_iff₀ (by positivity),one_mul]; exact one_le_pow₀ hp'
      _ ≤ _ := by linarith
  have hgap (z : ℝ) (hz : z ∈ F.loc) : ¬(d/20 ≤ |z-x| ∧ |z-x| ≤ d) := by
    have hz' : z ∈ F.wide p := by
      refine Finset.mem_image.mpr ⟨(0,z),Finset.mem_product.mpr ⟨by simp,hz⟩,by simp⟩
    exact fun he => hgood z hz' ⟨he.1,he.2.trans hub⟩
  obtain ⟨hy',he⟩ := F.mem_block.mp hy
  change |y-x| < d/20
  by_contra! hn
  have ht : d < |y-x| := lt_of_not_ge (fun hv => hgap y hy' ⟨hn,hv⟩)
  rw [lt_abs] at ht
  rcases ht with h₁|h₁
  · obtain ⟨u,hu,z,_,htu,htz,hdz⟩ :=
      F.block_cross hx hy' he.symm (t := x+d/2) (by linarith) (by linarith)
    change z ≤ u + d/10 at hdz
    exact hgap u hu ⟨by linarith [le_abs_self (u-x)],abs_le.mpr ⟨by linarith,by linarith⟩⟩
  · obtain ⟨u,hu,z,_,htu,htz,hdz⟩ :=
      F.block_cross hy' hx he (t := x-d/2) (by linarith) (by linarith)
    change z ≤ u + d/10 at hdz
    exact hgap u hu ⟨by linarith [neg_le_abs (u-x)],abs_le.mpr ⟨by linarith,by linarith⟩⟩

end DigitChanges.Jumps
