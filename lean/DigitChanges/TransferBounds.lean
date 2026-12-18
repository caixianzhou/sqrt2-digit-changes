import DigitChanges.TransferParameters

/-! Explicit, uniform bounds for the rescaled exceptional sets and the
precisions used to transfer the local theorem. -/
noncomputable section
namespace DigitChanges.Transfer
open PathScale
variable {N p : ℕ}

def width (N p : ℕ) : ℝ := 1 / (p:ℝ)^k N p
def loss (N p : ℕ) : ℝ := (T N p)⁻¹ * (N:ℝ)^(1/20:ℝ)

private theorem shift {z a b : ℝ} {i j l : ℕ} (hz : 1 ≤ z) (ha : a ≤ z^i)
    (hb : b ≤ 1 / z^j) (hb' : 0 ≤ b) (hl : i + l ≤ j) :
    a*b ≤ 1/z^l := by
  have hz' := zero_lt_one.trans_le hz
  refine (mul_le_mul ha hb hb' (by positivity)).trans ?_
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_add]
  exact pow_le_pow_right₀ hz hl

private theorem add_small {z a b : ℝ} {i j l : ℕ} (hz : 2 ≤ z) (ha : a ≤ 1 / z^i)
    (hb : b ≤ 1 / z^j) (hi : l+1 ≤ i) (hj : l+1 ≤ j) : a+b ≤ 1/z^l := by
  have hz0 : 0 < z := by linarith
  have hz1 : 1 ≤ z := by linarith
  have h1 := ha.trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hz1 hi))
  have h2 := hb.trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hz1 hj))
  refine (add_le_add h1 h2).trans ?_
  rw [← add_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,pow_succ']
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

namespace Good
variable (h : Good N p)
include h

theorem Tpos : 0 < T N p := by have := h.pos; unfold T; positivity
theorem losspos : 0 < loss N p := by
  have := h.Tpos
  have := zero_lt_one.trans h.hn
  unfold loss; positivity
theorem widthpos : 0 < width N p := by have := h.pos; unfold width; positivity

theorem zpower {i : ℕ} {a : ℝ} (hi : (1/10000:ℝ) * i = a) :
    Z N ^ i = (N:ℝ)^a := by
  rw [Z,← Real.rpow_mul_natCast (zero_lt_one.trans h.hn).le,hi]

theorem loss_bound : loss N p ≤ 1 / (Z N)^1600 := by
  have hz := h.zpos
  have hT := h.Tpos
  rw [loss,← h.zpower (i:=500) (by norm_num),inv_mul_eq_div,
    div_le_div_iff₀ hT (by positivity),one_mul,← pow_add]
  exact (pow_le_pow_right₀ h.z1 (by decide : 500 + 1600 ≤ 6999)).trans h.Tbounds.1

theorem width_upper : width N p ≤ 1 / (Z N)^25 :=
  one_div_le_one_div_of_le (pow_pos h.zpos _) h.kbounds.1

theorem width_lower : 1 / (Z N)^30 ≤ width N p :=
  one_div_le_one_div_of_le (pow_pos h.pos _) h.kbounds.2

theorem range_base : T N p * (10*(p:ℝ)^2) ≤ (N:ℝ)^(4/5:ℝ) := by
  have hp := h.pos
  have hz := h.zpos
  have h10 : 10 ≤ Z N := by linarith [h.zlarge]
  rw [← h.zpower (i:=8000) (by norm_num)]
  calc
    _ ≤ Z N ^ 7000 * ((Z N)^1 * (Z N)^2) := mul_le_mul h.Tbounds.2
      (mul_le_mul (by simpa using h10) (pow_le_pow_left₀ hp.le h.pz 2)
        (by positivity) (by positivity)) (by positivity) (by positivity)
    _ ≤ _ := by rw [← pow_add,← pow_add]; exact pow_le_pow_right₀ h.z1 (by decide)

theorem range_step {i : ℕ} (hi : i ≤ J N) :
    T N p * (p:ℝ)^i * (2*p) ≤ (N:ℝ)^(4/5:ℝ) := by
  have hp := h.pos
  have hz := h.zpos
  have hT := h.Tpos
  have h2 : 2 ≤ Z N := by linarith [h.zlarge]
  have hpow := (pow_le_pow_right₀ (show 1 ≤ (p:ℝ) by linarith [h.p5]) hi).trans h.J_bound
  rw [← h.zpower (i:=8000) (by norm_num)]
  calc
    _ ≤ Z N ^ 7000 * Z N * (Z N * Z N) := mul_le_mul
      (mul_le_mul h.Tbounds.2 hpow (by positivity) (by positivity))
      (mul_le_mul h2 h.pz hp.le hz.le) (by positivity) (by positivity)
    _ ≤ _ := by
      rw [← pow_succ,← pow_two,← pow_add]
      exact pow_le_pow_right₀ h.z1 (by decide)

theorem pull_error {i : ℕ} (hi : i ≤ J N) : (i:ℝ) * loss N p < width N p / 3 := by
  have hz := h.zpos
  rw [lt_div_iff₀ (by norm_num : (0:ℝ)<3),mul_right_comm]
  have hi' : (i:ℝ) ≤ Z N := (Nat.cast_le.mpr hi).trans h.J_le
  have hh : (i:ℝ) * 3 ≤ (Z N)^2 := by
    rw [pow_two]
    exact mul_le_mul hi' (by linarith [h.zlarge]) (by norm_num) hz.le
  have hlt : 1 / Z N ^ 31 < 1 / Z N ^ 30 :=
    one_div_lt_one_div_of_lt (by positivity)
      (pow_lt_pow_right₀ (by linarith [h.zlarge]) (by decide))
  exact (shift h.z1 hh h.loss_bound h.losspos.le (by decide : 2+31 ≤ 1600)).trans_lt
    (hlt.trans_le h.width_lower)

theorem count_upper {m : ℕ} (hm : (m:ℝ) ≤ R N ^ 4 + 1) : (m:ℝ) + 1 ≤ Z N := by
  have hr' : 1 ≤ R N ^ 4 := one_le_pow₀ (by linarith [h.hr])
  have hr'' := mul_le_mul_of_nonneg_left h.hr (show 0 ≤ R N ^ 4 by positivity)
  linarith only [hm,hr',hr'',h.tiny]

theorem transfer_width {m : ℕ} (hm : (m:ℝ) ≤ R N ^ 4 + 1) :
    ((m:ℝ)+1) * width N p ≤ ε N := by
  rw [ε,Real.rpow_neg (zero_lt_one.trans h.hn).le,← one_div,← h.zpower (i:=20) (by norm_num)]
  exact shift h.z1 (show (m:ℝ) + 1 ≤ Z N^1 by simpa using h.count_upper hm)
    h.width_upper h.widthpos.le (by decide)

theorem avoid_error {m : ℕ} (hm : (m:ℝ) ≤ R N ^ 4 + 1) :
    (m:ℝ) * (4*width N p) + loss N p < 1 := by
  have hz := h.zpos
  have hz2 : 2 ≤ Z N := by linarith [h.zlarge]
  have hm' : (m:ℝ)*4 ≤ Z N ^ 2 := by
    rw [pow_two]
    exact mul_le_mul (by linarith [h.count_upper hm]) (by linarith [h.zlarge])
      (by norm_num) hz.le
  rw [← mul_assoc]
  have hw := shift h.z1 hm' h.width_upper h.widthpos.le (by decide : 2+20 ≤ 25)
  have he := add_small hz2 hw h.loss_bound (by decide : 1+1 ≤ 20) (by decide)
  rw [pow_one] at he
  exact he.trans_lt ((div_lt_one hz).mpr (by linarith))

theorem square_bound {m : ℕ} (hm : (m:ℝ) ≤ R N ^ 4 + 1) :
    ((2*(K N p:ℝ)+6)*m+1) * ((2*(K N p:ℝ)+5)*((p:ℝ)^3 * loss N p) +
      1 / (p:ℝ)^(2*K N p)) + loss N p ≤ 1 / (p:ℝ)^K N p := by
  have hz := h.zpos
  have hp := h.pos
  have hz2 : 2 ≤ Z N := by linarith [h.zlarge]
  have hk : 2*(K N p:ℝ)+6 ≤ Z N^2 := by
    nlinarith only [h.zlarge,h.K_upper,h.rz]
  have ha : (2*(K N p:ℝ)+6)*m+1 ≤ Z N^3 := by
    rw [show Z N ^ 3 = Z N ^ 2 * Z N by ring]
    have hm' := mul_le_mul hk (h.count_upper hm) (by positivity) (by positivity)
    linarith only [hm',Nat.cast_nonneg (α:=ℝ) (K N p)]
  have hb : (2*(K N p:ℝ)+5)*(p:ℝ)^3 ≤ Z N^5 := by
    rw [show Z N ^ 5 = Z N ^ 2 * Z N ^ 3 by ring]
    exact mul_le_mul (by linarith) (pow_le_pow_left₀ hp.le h.pz 3) (by positivity) (by positivity)
  have hc : 1 / (p:ℝ)^(2*K N p) ≤ 1 / Z N^1600 := by
    apply one_div_le_one_div_of_le (by positivity)
    rw [mul_comm 2, pow_mul, show 1600 = 800 * 2 by rfl,pow_mul]
    exact pow_le_pow_left₀ (by positivity) h.Kbounds.1 2
  rw [← mul_assoc (2*(K N p:ℝ)+5)]
  have hd := shift h.z1 hb h.loss_bound h.losspos.le (by decide : 5+1500 ≤ 1600)
  have he := add_small hz2 hd hc (by decide : 1400+1 ≤ 1500) (by decide)
  have hf := h.losspos
  have hg := shift h.z1 ha he (by positivity) (by decide : 3+1000 ≤ 1400)
  exact (add_small hz2 hg h.loss_bound (by decide : 900+1 ≤ 1000) (by decide)).trans
    (one_div_le_one_div_of_le (by positivity) h.Kbounds.2)

end Good
end DigitChanges.Transfer
