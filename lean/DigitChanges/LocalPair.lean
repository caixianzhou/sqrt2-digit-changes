import DigitChanges.LocalWindow

/-! Existence of an additional representation for each good pair and active cluster. -/

noncomputable section
namespace DigitChanges.Jumps
variable {R : Type*} [CommRing R] [NoZeroDivisors R] {F : Jumps R}
    {p A : ℝ} {v a : R} {K k₁ k₂ r : ℕ} {x z : ℝ}

def inWindow (F : Jumps R) (x w δ z q : ℝ) : Prop :=
  q ∈ Set.Icc (x + w*z - w*δ/3) (x + w*F.last δ z + w*δ/3)

omit [NoZeroDivisors R] [CommRing R] in
theorem inWindow_order {w δ q : ℝ} (hw : 0 < w) (hd : 0 < δ) {y : ℝ}
    (h₁ : F.last δ z + δ < y)
    (h₂ : F.inWindow x w δ z q) (h₃ : F.inWindow x w δ y q) : False := by
  linarith only [h₂.2,h₃.1,mul_lt_mul_of_pos_left h₁ hw,mul_pos hw hd]

omit [NoZeroDivisors R] in
theorem inWindow_unique {w δ q : ℝ} (hw : 0 < w) (hd : 0 < δ) {y : ℝ}
    (hz : z ∈ (F.coarsen δ).loc) (hy : y ∈ (F.coarsen δ).loc)
    (h₂ : F.inWindow x w δ z q) (h₃ : F.inWindow x w δ y q) : z = y := by
  rcases lt_trichotomy z y with h|h|h
  · exact (inWindow_order hw hd (F.block_sep hz hy h) h₂ h₃).elim
  · exact h
  · exact (inWindow_order hw hd (F.block_sep hy hz h) h₃ h₂).elim

set_option maxHeartbeats 800000 in
theorem Pattern.window_pair
    (h : F.Pattern p A v) (hp : 5 ≤ p) (h₂ : (2 : R) ≠ 0) (hA : A ∈ Set.Icc (1 : ℝ) 2)
    (hclear : ∀ y ∈ F.loc, A + clearance F.loc.card ≤ y ∧ y + clearance F.loc.card ≤ p*A)
    (hK : 200 ≤ K) (hk₁ : 16*k₁ ≤ K) (hk₂ : 16*k₂ ≤ K)
    (hd' : 1/p^k₂ ≤ clearance F.loc.card) (hr : r ∈ scales K)
    (hx : x ∈ F.loc) (hrep : ∀ ε ≤ 1/p^k₁, ∑ y ∈ F.block ε x, F.weight y ≠ 0)
    (hgood : ∀ y ∈ F.wide p, ¬ obstructs p k₂ y (x,r))
    (hz : z ∈ (F.coarsen (1/p^k₂)).loc)
    (hbase : discrepancy (10*p^2) ((F.truncated p K v).conv (F.truncated p K v))
         (fun _ => a) ≤ 1 / p^K) :
    ∃ s ∈ (F.truncated p K v).loc, ∃ t ∈ (F.truncated p K v).loc,
      t ≤ s ∧ F.inWindow x (1/p^r) (1/p^k₂) z (s+t) ∧ (1/p^r)*(1/p^k₂)/20 ≤ |s-x| := by
  have : Nontrivial R := ⟨2,0,h₂⟩
  have hp' : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hA0 : 0 < A := by linarith [hA.1]
  let w := 1/p^r
  let δ := 1/p^k₂
  let d := w*δ
  have hw : 0 < w := by unfold w; positivity
  have hd : 0 < δ := by unfold δ; positivity
  have hd0 : 0 < d := mul_pos hw hd
  have hsm : 40*p*w < 1/p^k₁ := scale_small hp hK hk₁ hr
  have hw' := hsm.trans_le (unit_pow hp k₁)
  have hdel : δ ≤ 1 := unit_pow hp k₂
  have hw1 : w ≤ 1 := unit_pow hp r
  have hcut : cut p K < w/2 := cut_lt_scale hp hK hk₂ hr
  have hcut' : cut p K ≤ p^(0 : ℤ)*A := by rw [zpow_zero,one_mul]; linarith [hA.1]
  have hcut'' : cut p K ≤ p^(-(r : ℤ))*A := by
    rw [scale_pow]
    exact le_trans (show cut p K ≤ w by linarith) (le_mul_of_one_le_right hw.le hA.1)
  have hi : (0 : ℤ) ∈ tiles K := by rw [tiles,Finset.mem_Ico]; omega
  have hj : -(r : ℤ) ∈ tiles K := by
    have hu := (Finset.mem_Icc.mp hr).2
    rw [tiles,Finset.mem_Ico]; omega
  let L (s : ℝ) := ∃ y ∈ F.block (d/10) x, s = p^(0 : ℤ)*y
  let S (t : ℝ) := ∃ y ∈ F.block δ z, t = p^(-(r : ℤ))*y
  let T := F.truncated p K v
  have hl : T.mass L ≠ 0 := by
    have hle : d/10 ≤ 1/p^k₁ := by
      have hdw : d ≤ w := mul_le_of_le_one_right hw.le hdel
      linarith [mul_le_mul_of_nonneg_right hp hw.le]
    have he := h.scaled_mass hp' hA0 hi hcut'
      (show F.block (d/10) x ⊆ F.loc from Finset.filter_subset ..)
    change T.mass L = _ at he
    rw [he]
    exact mul_ne_zero (by simp [alt]) (hrep _ hle)
  have hs : T.mass S ≠ 0 := by
    have he := h.scaled_mass hp' hA0 hj hcut''
      (show F.block δ z ⊆ F.loc from Finset.filter_subset ..)
    change T.mass S = _ at he
    rw [he]
    exact mul_ne_zero (by unfold alt; split <;> simp) (F.active_weight hz)
  have hdisj : ∀ u ∈ T.loc, L u → S u → False := by
    rintro u _ ⟨b,hb,he⟩ ⟨c,hc,he'⟩
    have hb' := (h.interior _ (F.mem_block.mp hb).1).1
    have hc' := (h.interior _ (F.mem_block.mp hc).1).2
    rw [zpow_zero,one_mul] at he
    rw [scale_pow] at he'
    change u = w*c at he'
    have hmax : c ≤ p*2 := hc'.le.trans (mul_le_mul_of_nonneg_left hA.2 hp0.le)
    linarith [hA.1,mul_le_mul_of_nonneg_left hmax hw.le]
  have hgeom := h.window_geom hp hA hx hz hd hdel hw hw'
  have he : discrepancy (10*p^2) (T.conv T) (fun _ => a) < d/4 :=
    hbase.trans_lt (window_error hp hK hk₂ hr)
  let l := x+w*z-d/3
  let b := x+w*z-d/20
  let c := x+w*F.last δ z+d/20
  let u := x+w*F.last δ z+d/3
  have hbc : b ≤ c := by
    have hle := (F.block_bounds hz (F.last_mem (F.coarsen_sub δ hz))).1
    unfold b c
    linarith [mul_le_mul_of_nonneg_left hle hw.le]
  have he₁ : discrepancy (10*p^2) (T.conv T) (fun _ => a) < b-l := by unfold b l; linarith
  have he₂ : discrepancy (10*p^2) (T.conv T) (fun _ => a) < u-c := by unfold u c; linarith
  have hin : ∀ s ∈ T.loc, ∀ t ∈ T.loc, L s → S t → s+t ∈ Set.Icc b c := by
    rintro s _ t _ ⟨y,hy,ey⟩ ⟨q,hq,eq⟩
    rw [zpow_zero,one_mul] at ey
    rw [scale_pow] at eq
    change t = w*q at eq
    have hnear : |y-x| < d/20 := h.small_block hp hA hx hgood hy
    rw [abs_lt] at hnear
    obtain ⟨hlq,huq⟩ := F.block_bounds hz hq
    unfold b c
    exact ⟨by linarith [mul_le_mul_of_nonneg_left hlq hw.le],
           by linarith [mul_le_mul_of_nonneg_left huq hw.le]⟩
  obtain ⟨s,hs',t,ht',hts,hwin,hno⟩ := T.extra_pair (a := l) (d := u) hgeom.1 hgeom.2.1
    hbc he₁ he₂ hdisj hin (mul_ne_zero (mul_ne_zero h₂ hl) hs)
  refine ⟨s,hs',t,ht',hts,hwin,?_⟩
  change d/20 ≤ |s-x|
  by_contra! hlt
  have htS : S t := h.recognize hp hA hclear hz hd hd' hcut hlt ht' hwin
  have hdx : d ≤ clearance F.loc.card :=
    (mul_le_of_le_one_left hd.le hw1).trans hd'
  have hnear := abs_lt.mp hlt
  have hsi : A < s ∧ s < p*A := by
    obtain ⟨h₁,h₃⟩ := hclear x hx
    constructor <;> linarith
  have hmem : s ∈ F.loc := by
    apply h.on_orbit hp' hA0 (K := K) (j := 0) _ _ hsi
    · simpa using hs'
    · rw [zpow_zero,one_mul]
      exact hcut.trans ((show w/2 ≤ A by linarith only [hw1,hA.1]).trans_lt hsi.1)
  have hsL : L s := by
    refine ⟨s,F.mem_block.mpr ⟨hmem,F.anchor_eq_of_near hmem hx ?_⟩, by simp⟩
    linarith
  exact hno (Or.inl ⟨hsL,htS⟩)

end DigitChanges.Jumps
