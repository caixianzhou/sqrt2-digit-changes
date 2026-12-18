import DigitChanges.PathScale
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
Uniform geometric scales. The auxiliary quantity Z = N^(1/10000)
allows all final comparisons to be made with small integer powers of Z.
-/
noncomputable section
namespace DigitChanges.Transfer
open PathScale Filter
variable {N p : ℕ}

def Z (N : ℕ) : ℝ := (N:ℝ) ^ (1/10000:ℝ)
def j (N p : ℕ) : ℕ := ⌊(7/10:ℝ) * R N / Real.log p⌋₊
def K (N p : ℕ) : ℕ := j N p / 8
def k (N p : ℕ) : ℕ := K N p / 32
def T (N p : ℕ) : ℝ := (p:ℝ) ^ j N p

structure Ready (N : ℕ) : Prop where
  hn : 1 < (N:ℝ)
  hr : 40000 ≤ R N
  hl : 1 ≤ L N
  long : 100^5 * (L N)^5 ≤ R N
  tiny : (R N)^5 ≤ Z N

theorem ready_eventually : ∀ᶠ N : ℕ in atTop, Ready N := by
  have hn : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hr : Tendsto R atTop atTop := Real.tendsto_log_atTop.comp hn
  have hl : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp hr
  have ht := (Real.tendsto_exp_div_pow_atTop 5).comp hl
  have hz := (Real.tendsto_exp_div_pow_atTop 5).comp
    (show Tendsto (fun N => R N / 10000) atTop atTop from
      hr.atTop_div_const (by norm_num))
  filter_upwards [hn.eventually (eventually_gt_atTop 1), tendsto_atTop.mp hr 40000,
    tendsto_atTop.mp hl 1,tendsto_atTop.mp ht (100^5),tendsto_atTop.mp hz (10000^5)]
    with N hn' hr' hl' ht' hz'
  have hr0 : 0 < R N := by linarith
  have hl0 : 0 < L N := by linarith
  refine ⟨hn',hr',hl',?_,?_⟩
  · change 100^5 ≤ Real.exp (L N) / (L N)^5 at ht'
    have he : Real.exp (L N) = R N := Real.exp_log hr0
    rw [he] at ht'
    exact (le_div_iff₀ (by positivity)).mp ht'
  · change 10000^5 ≤ Real.exp (R N / 10000) / (R N / 10000)^5 at hz'
    have h := (le_div_iff₀ (by positivity)).mp hz'
    rw [Z,Real.rpow_def_of_pos (zero_lt_one.trans hn'),show Real.log N * (1/10000) = R N/10000 by
      unfold R; ring]
    exact (show (R N)^5 = 10000^5 * (R N / 10000)^5 by ring).trans_le h

structure Good (N p : ℕ) : Prop extends Ready N where
  hp : 5 ≤ p
  hpr : (p:ℝ) ≤ R N

namespace Good
variable (h : Good N p)
include h

theorem p5 : 5 ≤ (p:ℝ) := by exact_mod_cast h.hp
theorem pos : 0 < (p:ℝ) := by linarith [h.p5]
theorem rpos : 0 < R N := by linarith [h.hr]
theorem lpos : 0 < L N := zero_lt_one.trans_le h.hl
theorem hpos : 0 < H N := div_pos h.rpos h.lpos
theorem rz : R N ≤ Z N :=
  (le_self_pow₀ (show 1 ≤ R N by linarith [h.hr]) (by decide : 5 ≠ 0)).trans h.tiny
theorem zlarge : 40000 ≤ Z N := h.hr.trans h.rz
theorem zpos : 0 < Z N := by linarith [h.zlarge]
theorem z1 : 1 ≤ Z N := by linarith [h.zlarge]
theorem pz : (p:ℝ) ≤ Z N := h.hpr.trans h.rz
theorem logz : Real.log (Z N) = R N / 10000 := by
  rw [Z,Real.log_rpow (zero_lt_one.trans h.hn)]; unfold R; ring
theorem plog : 1/2 ≤ Real.log p := by
  have hp0 := h.pos
  have hl := Real.log_le_sub_one_of_pos (by positivity : 0 < (p:ℝ)⁻¹)
  rw [Real.log_inv] at hl
  have h' := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<5) h.p5
  rw [one_div (p:ℝ)] at h'
  linarith
theorem plogPos : 0 < Real.log p := by linarith [h.plog]
theorem plogL : Real.log p ≤ L N := Real.log_le_log h.pos h.hpr
theorem plogZ : Real.log p ≤ R N / 10000 :=
  (Real.log_le_log h.pos h.pz).trans_eq h.logz

theorem div_upper {d : ℕ} (_hd : 0 < d) :
    (d:ℝ) * ((j N p / d : ℕ) : ℝ) * Real.log p ≤ 7/10 * R N := by
  have hp := h.plogPos
  have hr := h.rpos
  have hj : (j N p:ℝ) ≤ 7/10 * R N / Real.log p := Nat.floor_le (by positivity)
  exact (mul_le_mul_of_nonneg_right (show (d:ℝ)*((j N p/d:ℕ):ℝ) ≤ j N p by
    exact_mod_cast Nat.mul_div_le (j N p) d) hp.le).trans ((le_div_iff₀ hp).mp hj)

theorem div_lower {d : ℕ} (hd : 0 < d) :
    7/10 * R N ≤ (d:ℝ) * (((j N p / d : ℕ) : ℝ) + 1) * Real.log p := by
  have hp := h.plogPos
  have hj : 7/10 * R N / Real.log p < (j N p:ℝ) + 1 := Nat.lt_floor_add_one _
  have hdiv : (j N p:ℝ) + 1 ≤ (d:ℝ) * (((j N p/d:ℕ):ℝ)+1) := by
    exact_mod_cast (Nat.lt_mul_div_succ (j N p) hd)
  exact (div_le_iff₀ hp).mp (hj.le.trans hdiv)

theorem powers {d l u : ℕ} (hd : 0 < d) (hl : d*(l+1) ≤ 7000) (hu : 7000 ≤ d*u) :
    Z N ^ l ≤ (p:ℝ) ^ (j N p / d) ∧ (p:ℝ) ^ (j N p / d) ≤ Z N ^ u := by
  have hz := h.zpos
  have hp := h.pos
  have hr := h.rpos
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  constructor
  · apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow,Real.log_pow,h.logz]
    apply le_of_mul_le_mul_left _ hd'
    have hl' : (d:ℝ)*((l:ℝ)+1) ≤ 7000 := by exact_mod_cast hl
    linarith only [mul_le_mul_of_nonneg_right hl' hr.le,
      mul_le_mul_of_nonneg_left h.plogZ hd'.le,h.div_lower hd]
  · apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow,Real.log_pow,h.logz]
    apply le_of_mul_le_mul_left _ hd'
    have hu' : 7000 ≤ (d:ℝ)*(u:ℝ) := by exact_mod_cast hu
    linarith only [mul_le_mul_of_nonneg_right hu' hr.le,h.div_upper hd]

theorem Tbounds : Z N ^ 6999 ≤ T N p ∧ T N p ≤ Z N ^ 7000 := by
  simpa [T] using h.powers (d:=1) (l:=6999) (u:=7000) (by decide) (by decide) (by decide)

theorem Kbounds : Z N ^ 800 ≤ (p:ℝ) ^ K N p ∧ (p:ℝ) ^ K N p ≤ Z N ^ 900 :=
  h.powers (d:=8) (by decide) (by decide) (by decide)

theorem kbounds : Z N ^ 25 ≤ (p:ℝ) ^ k N p ∧ (p:ℝ) ^ k N p ≤ Z N ^ 30 := by
  simpa only [k,K,Nat.div_div_eq_div_mul] using
    h.powers (d:=256) (l:=25) (u:=30) (by decide) (by decide) (by decide)

theorem K_upper : (K N p:ℝ) ≤ R N := by
  have h1 := mul_le_mul_of_nonneg_left h.plog (Nat.cast_nonneg (α:=ℝ) (K N p))
  have h2 := h.div_upper (d:=8) (by decide)
  norm_num at h2
  unfold K at *
  linarith only [h1,h2,h.rpos]

theorem K_lower : H N / 16 ≤ (K N p:ℝ) := by
  have h1 := mul_le_mul_of_nonneg_left h.plogL (Nat.cast_nonneg (α:=ℝ) (K N p))
  have h2 := h.div_lower (d:=8) (by decide)
  norm_num at h2
  unfold K H at *
  rw [div_right_comm,div_le_iff₀ h.lpos]
  linarith only [h1,h2,h.plogZ,h.rpos]

theorem K_big : 100000 * L N ≤ (K N p:ℝ) := by
  refine le_trans ?_ h.K_lower
  have h2 := pow_le_pow_right₀ h.hl (by decide : 2 ≤ 5)
  rw [H,div_right_comm,le_div_iff₀ h.lpos]
  linarith only [h.long,h2,sq_nonneg (L N)]

theorem K_pos : 1 ≤ K N p := by
  have hh : (1:ℝ) ≤ K N p := by linarith [h.K_big,h.hl]
  exact_mod_cast hh

theorem K_fifth : (R N)^4 + 1 ≤ (K N p:ℝ)^5 := by
  have hr := h.rpos
  have hl := h.lpos
  have h1 := pow_le_pow_left₀ (show 0 ≤ H N / 16 from div_nonneg h.hpos.le (by norm_num))
    h.K_lower 5
  refine le_trans ?_ h1
  rw [H,show R N / L N / 16 = R N / (L N * 16) by field_simp,div_pow,le_div_iff₀ (by positivity)]
  have hr' := one_le_pow₀ (n:=4) (show 1 ≤ R N by linarith [h.hr])
  have h2 := mul_le_mul_of_nonneg_right h.long (show 0 ≤ (R N)^4 by positivity)
  have h3 := mul_le_mul_of_nonneg_right hr' (show 0 ≤ (L N)^5 by positivity)
  linarith only [h2,h3,show 0 ≤ (L N)^5 by positivity]

theorem k_lower : (K N p:ℝ) ≤ 64 * (k N p:ℝ) := by
  have ht : (64:ℝ) ≤ K N p := by linarith [h.K_big,h.hl]
  have ht' : 64 ≤ K N p := by exact_mod_cast ht
  exact_mod_cast (show K N p ≤ 64 * k N p by unfold k; omega)

theorem k_half : H N / 4096 ≤ ((k N p/2:ℕ):ℝ) := by
  have ht : (128:ℝ) ≤ K N p := by linarith [h.K_big,h.hl]
  have ht' : 128 ≤ K N p := by exact_mod_cast ht
  have hh : (K N p:ℝ) ≤ 256 * ((k N p / 2:ℕ):ℝ) := by
    exact_mod_cast (show K N p ≤ 256*(k N p/2) by unfold k; omega)
  linarith only [h.K_lower,hh]

theorem k_precision : 30 * Real.logb p (K N p) + 20 ≤ (k N p:ℝ) := by
  have hk0 : 0 < (K N p:ℝ) := by exact_mod_cast h.K_pos
  have hk : Real.logb p (K N p) ≤ 2 * L N := by
    rw [Real.logb,div_le_iff₀ h.plogPos]
    have hr : Real.log (K N p) ≤ L N := Real.log_le_log hk0 h.K_upper
    linarith only [hr,mul_le_mul_of_nonneg_left h.plog h.lpos.le]
  linarith only [hk,h.K_big,h.hl,h.k_lower]

theorem J_bound : (p:ℝ) ^ J N ≤ Z N := by
  have hp := h.pos
  have hz := h.zpos
  apply (Real.log_le_log_iff (by positivity) hz).mp
  rw [Real.log_pow,h.logz]
  calc
    _ ≤ (J N : ℝ) * L N := mul_le_mul_of_nonneg_left h.plogL (Nat.cast_nonneg _)
    _ ≤ (H N / 10000)*L N := mul_le_mul_of_nonneg_right
      (Nat.floor_le (div_nonneg h.hpos.le (by norm_num))) h.lpos.le
    _ = _ := by rw [H,div_right_comm,div_mul_cancel₀ _ h.lpos.ne']

theorem J_le : (J N:ℝ) ≤ Z N := by
  calc
    _ ≤ H N / 10000 := Nat.floor_le (div_nonneg h.hpos.le (by norm_num))
    _ ≤ H N := div_le_self h.hpos.le (by norm_num)
    _ ≤ R N := div_le_self h.rpos.le h.hl
    _ ≤ _ := h.rz

end Good
end DigitChanges.Transfer
