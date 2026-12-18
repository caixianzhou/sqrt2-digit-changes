import DigitChanges.Transfer

/-! Translate a Chebyshev-sized prime set at X to the required logarithmic
scale Y = log N / (100 log log N). -/
noncomputable section
namespace DigitChanges
open PathScale Filter

def PrimeCount (b : ℕ) (a : ℤ) : Prop :=
  ∃ β : ℝ, 0 < β ∧ ∀ᶠ X : ℕ in atTop, ∃ P : Finset ℕ,
    β * X ≤ P.card * Real.log X ∧
    ∀ p ∈ P, p.Prime ∧ 5 ≤ p ∧ p ≤ X ∧ (b:ZMod p) ≠ 0 ∧
      (a:ZMod p)^((p-1)/2) = -1

theorem supply_of_count {b : ℕ} {a : ℤ} (h : PrimeCount b a) : PrimeSupply b a := by
  obtain ⟨β,hβ,h⟩ := h
  obtain ⟨X₀,hX₀⟩ := eventually_atTop.mp h
  refine ⟨β/200,by positivity,?_⟩
  have hn : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hr : Tendsto R atTop atTop := Real.tendsto_log_atTop.comp hn
  have hl : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp hr
  have hh : Tendsto H atTop atTop := by
    apply ((Real.tendsto_exp_div_pow_atTop 1).comp hl).congr'
    filter_upwards [hr.eventually (eventually_gt_atTop 0)] with N hR
    simp [H,L, Real.exp_log hR]
  filter_upwards [tendsto_atTop.mp hl 1,tendsto_atTop.mp hh (100*((X₀:ℝ)+1)),
    hr.eventually (eventually_gt_atTop 0)] with N hl' hh' hr'
  let Y := R N / (100*L N)
  let X := ⌊Y⌋₊
  have hl0 : 0 < L N := zero_lt_one.trans_le hl'
  have hy : (X₀:ℝ) + 1 ≤ Y := by
    unfold Y
    rw [le_div_iff₀ (by positivity)]
    unfold H at hh'
    linarith only [(le_div_iff₀ hl0).mp hh']
  have hy' : 1 ≤ Y := by linarith [Nat.cast_nonneg (α:=ℝ) X₀]
  have hx : X₀ + 1 ≤ X := Nat.le_floor (by exact_mod_cast hy)
  obtain ⟨P,hP,hp⟩ := hX₀ X (by omega)
  have hxY : (X:ℝ) ≤ Y := Nat.floor_le (zero_le_one.trans hy')
  have hx0 : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hlog : Real.log X ≤ L N :=
    Real.log_le_log hx0 (hxY.trans (div_le_self hr'.le (by linarith : 1 ≤ 100*L N)))
  refine ⟨P,?_,?_⟩
  · have hlow : Y/2 ≤ (X:ℝ) := (Nat.div_two_lt_floor hy').le
    have h1 := ((mul_le_mul_of_nonneg_left hlow hβ.le).trans hP).trans
      (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _))
    unfold Y at h1
    field_simp at h1 ⊢
    linarith only [h1]
  · intro p hmem
    obtain ⟨h1,h2,h3,h4,h5⟩ := hp p hmem
    exact ⟨h1,h2,(Nat.cast_le.mpr h3).trans hxY,h4,h5⟩

theorem cast_nonzero_of_lt {m p : ℕ} (hm : 0 < m) (hp : m < p) : (m:ZMod p) ≠ 0 :=
  fun he => Nat.not_dvd_of_pos_of_lt hm hp ((ZMod.natCast_eq_zero_iff m p).mp he)

end DigitChanges
