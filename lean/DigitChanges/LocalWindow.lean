import DigitChanges.LocalClearance
import DigitChanges.LocalAdmissible
import DigitChanges.LocalBlocks

/-! Quantitative parameters and endpoint geometry for the representation windows. -/

noncomputable section
namespace DigitChanges.Jumps

theorem unit_pow {p : ℝ} (hp : 5 ≤ p) (k : ℕ) : 1 / p^k ≤ 1 := by
  have hp' : 1 ≤ p := by linarith
  have hp0 : 0 < p := by linarith
  rw [div_le_iff₀ (by positivity),one_mul]
  exact one_le_pow₀ hp'

theorem fine_clear {K k m : ℕ} {p : ℝ} (hp : 5 ≤ p) (hK : 1 ≤ K) (hm : m ≤ K^5)
    (hk : 30 * Real.logb p K + 20 ≤ k) : 1/p^k ≤ clearance m := by
  have hK' : 1 ≤ (K : ℝ) := by exact_mod_cast hK
  have hm' : (m : ℝ) ≤ (K : ℝ)^5 := by exact_mod_cast hm
  have hp' : 1 ≤ p := by linarith
  have h₁ : (200 : ℝ) ≤ p^9 := le_trans (by norm_num : (200 : ℝ) ≤ 5^9) (by gcongr)
  unfold clearance
  refine one_div_le_one_div_of_le (by positivity) ?_
  calc
    _ ≤ (K : ℝ)^5 * 200 := by linarith [one_le_pow₀ (n := 5) hK']
    _ ≤ (K : ℝ)^15 * p^9 := by gcongr; norm_num
    _ ≤ p^(k/2) := precision_denominator hp hK hk
    _ ≤ p^k := pow_le_pow_right₀ hp' (by omega)

theorem window_error {K k r : ℕ} {p : ℝ} (hp : 5 ≤ p) (hK : 200 ≤ K)
    (hk : 16*k ≤ K) (hr : r ∈ scales K) :
    1/p^K < (1/p^r)*(1/p^k)/4 := by
  have hp' : 1 ≤ p := by linarith
  have hp0 : 0 < p := by linarith
  have hru := (Finset.mem_Icc.mp hr).2
  have he : p^r*p^k*4 < p^K := by
    calc
      _ < p^r*p^k*p := by gcongr; linarith
      _ = p^(r+k+1) := by rw [pow_succ, pow_add]
      _ ≤ p^K := pow_le_pow_right₀ hp' (by omega)
  field_simp
  linarith

theorem cut_lt_scale {K k r : ℕ} {p : ℝ} (hp : 5 ≤ p) (hK : 200 ≤ K)
    (hk : 16*k ≤ K) (hr : r ∈ scales K) :
    cut p K < (1/p^r)/2 := by
  have hp' : 1 ≤ p := by linarith
  have hp0 : 0 < p := by linarith
  have h₁ : cut p K ≤ 1/p^K := one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ hp' (by omega))
  have h₂ := window_error hp hK hk hr
  have h₃ := mul_le_mul_of_nonneg_left (unit_pow hp k) (by positivity : 0 ≤ 1/p^r)
  linarith [show 0 < 1/p^r by positivity]

theorem scale_pow {p : ℝ} (r : ℕ) : p^(-(r : ℤ)) = 1/p^r := by
  rw [zpow_neg,zpow_natCast,one_div]

variable {R : Type*} [CommRing R] {F : Jumps R} {p A : ℝ} {v : R}

theorem Pattern.window_geom (h : F.Pattern p A v) (hp : 5 ≤ p)
    (hA : A ∈ Set.Icc (1 : ℝ) 2) {x z δ w : ℝ} (hx : x ∈ F.loc)
    (hz : z ∈ (F.coarsen δ).loc) (_hd : 0 < δ) (hd' : δ ≤ 1)
    (hw : 0 < w) (hw' : 40*p*w < 1) :
    let l := x + w*z - w*δ/3
    let u := x + w*F.last δ z + w*δ/3
    0 ≤ l ∧ u ≤ 10*p^2 ∧ (∀ q ∈ Set.Icc l u, w/2 ≤ q-x ∧ q-x ≤ 3*p*w) := by
  have h₀ := h.interior x hx
  have hz' := F.coarsen_sub δ hz
  have h₁ := h.interior z hz'
  have h₂ := h.interior _ (F.mem_block.mp (F.last_mem (δ := δ) hz')).1
  have h₃ : w*δ ≤ w := mul_le_of_le_one_right hw.le hd'
  have h₄ : w ≤ w*z := le_mul_of_one_le_right hw.le (hA.1.trans h₁.1.le)
  have h₅ : w*F.last δ z ≤ w*(p*2) :=
    mul_le_mul_of_nonneg_left (h₂.2.le.trans (by gcongr; linarith [hA.2])) hw.le
  have h₆ : w ≤ p*w := le_mul_of_one_le_left hw.le (by linarith)
  have h₇ : x ≤ p*2 := h₀.2.le.trans (by gcongr; linarith [hA.2])
  dsimp only
  refine ⟨by linarith [hA.1],by nlinarith,?_⟩
  intro q hq
  exact ⟨by linarith [hq.1],by linarith [hq.2]⟩

/-- A smaller summand in the window, paired with a point sufficiently close
to x, has to lie in the scaled block being tested. -/
theorem Pattern.recognize (h : F.Pattern p A v) (hp : 5 ≤ p)
    (hA : A ∈ Set.Icc (1 : ℝ) 2)
    (hclear : ∀ y ∈ F.loc, A + clearance F.loc.card ≤ y ∧ y + clearance F.loc.card ≤ p*A)
    {x z δ s t : ℝ} {K r : ℕ}
    (hz : z ∈ (F.coarsen δ).loc) (hd : 0 < δ) (hd' : δ ≤ clearance F.loc.card)
    (hcut : cut p K < (1/p^r)/2)
    (hs : |s-x| < (1/p^r)*δ/20) (ht : t ∈ (F.truncated p K v).loc)
    (hsum : s+t ∈ Set.Icc (x+1/p^r*z-(1/p^r)*δ/3)
      (x+1/p^r*F.last δ z+(1/p^r)*δ/3)) :
    ∃ y ∈ F.block δ z, t = p^(-(r : ℤ))*y := by
  have hp' : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hA0 : 0 < A := by linarith [hA.1]
  have hw : 0 < 1/p^r := by positivity
  let y := t/(1/p^r)
  have he : t = p^(-(r : ℤ))*y := by unfold y; rw [scale_pow]; field_simp
  have hδ := mul_pos hw hd
  have hxl := (hclear z (F.coarsen_sub δ hz)).1
  have hxu := (hclear _ (F.mem_block.mp (F.last_mem (δ := δ) (F.coarsen_sub δ hz))).1).2
  rw [abs_lt] at hs
  have hy₁ : z-δ/2 ≤ y := by
    apply (le_div_iff₀' hw).mpr
    linarith [hsum.1]
  have hy₂ : y ≤ F.last δ z + δ/2 := by
    apply (div_le_iff₀' hw).mpr
    linarith [hsum.2]
  have hy : A < y ∧ y < p*A := ⟨by linarith,by linarith⟩
  have hct : cut p K < t := by
    rw [he,scale_pow]
    exact hcut.trans_le (by linarith [mul_lt_mul_of_pos_left (hA.1.trans_lt hy.1) hw])
  have hmem := h.on_orbit hp' hA0 (he ▸ ht) (he ▸ hct) hy
  exact ⟨y,F.within_block hz hmem (by linarith) (by linarith), he⟩

end DigitChanges.Jumps
