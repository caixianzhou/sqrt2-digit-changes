import DigitChanges.Local
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Uniform numerical bounds in the decreasing precision lemma. -/

noncomputable section
open MeasureTheory
namespace DigitChanges

/-- A consequence of the logarithmic lower bound, including rounding down. -/
theorem precision_denominator {p : ℝ} {K k : ℕ}
    (hp : 5 ≤ p) (hK : 1 ≤ K) (hk : 30 * Real.logb p K + 20 ≤ k) :
    (K : ℝ)^15 * p^9 ≤ p^(k / 2) := by
  have hp' : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hr : (k : ℝ) ≤ 2 * ↑(k/2) + 1 := by
    exact_mod_cast (show k ≤ 2 * (k/2) + 1 by omega)
  rw [← Real.rpow_natCast p (k/2), ← Real.logb_le_iff_le_rpow hp' (by positivity),
    Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
    Real.logb_self_eq_one hp']
  push_cast
  linarith

/-- Equation (prec) bounded by the target error. No asymptotic constants are needed. -/
theorem precision_bound {p : ℝ} {K k m : ℕ}
    (hp : 5 ≤ p) (hK : 1 ≤ K) (hm : m ≤ K^5)
    (hlo : 30 * Real.logb p K + 20 ≤ k) (hhi : 16 * k ≤ K) :
    1 / p^K + 16 * K * m * (20 * p^2 * m * (1 / p^k) + 1 / p^(2 * (k/2)))
      ≤ 1 / p^(k/2) := by
  have hp' : 1 ≤ p := by linarith
  have hp0 : 0 < p := by linarith
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hm' : (m : ℝ) ≤ (K : ℝ)^5 := by exact_mod_cast hm
  have hD := precision_denominator hp hK hlo
  have hfull : 5 * p^(k/2) ≤ p^K := by
    calc
      _ ≤ p * p^(k/2) := by gcongr
      _ = p^(k/2 + 1) := (pow_succ' _ _).symm
      _ ≤ _ := pow_le_pow_right₀ hp' (by omega)
  have hsq : p^(2*(k/2)) ≤ p^k := pow_le_pow_right₀ hp' (by omega)
  have hconst :
      2 * (16 * K * m * (20 * p^2 * m + 1)) ≤ p^(k/2) := by
    have h1 : 1 ≤ p^2 * (K : ℝ)^5 := one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ hp') (one_le_pow₀ hK')
    have h2 : (672 : ℝ) ≤ p^7 :=
      le_trans (by norm_num : (672 : ℝ) ≤ 5^7) (by gcongr)
    calc
      _ ≤ 2 * (16 * K * (K : ℝ)^5 * (20 * p^2 * (K : ℝ)^5 + p^2 * (K : ℝ)^5)) := by
        gcongr
      _ = 672 * p^2 * (K : ℝ)^11 := by ring
      _ ≤ p^7 * p^2 * (K : ℝ)^15 := by gcongr; norm_num
      _ = (K : ℝ)^15 * p^9 := by ring
      _ ≤ _ := hD
  calc
    _ ≤ 1 / (5 * p^(k/2)) +
        16 * K * m * (20 * p^2 * m * (1 / p^(2*(k/2))) + 1 / p^(2*(k/2))) := by
          gcongr
    _ = 1 / (5 * p^(k/2)) + (16 * K * m * (20 * p^2 * m + 1)) / (p^(k/2))^2 := by
          rw [mul_comm 2 (k/2), pow_mul]
          ring
    _ ≤ 1 / (5 * p^(k/2)) + (p^(k/2) / 2) / (p^(k/2))^2 := by
          gcongr
          linarith only [hconst]
    _ ≤ 1 / p^(k/2) := by
          field_simp
          nlinarith [show 0 < p^(k/2) by positivity]

/-- The complete transfer from step disagreement and jump counts to a new square estimate. -/
theorem Jumps.transfer_precision {R : Type*} [CommRing R] {F H : Jumps R}
    {p M : ℝ} {K k m : ℕ} {a : R}
    (hp : 5 ≤ p) (hK : 1 ≤ K) (hm : m ≤ K^5) (hm0 : 1 ≤ m)
    (hlo : 30 * Real.logb p K + 20 ≤ k) (hhi : 16 * k ≤ K)
    (hF : F.loc.card ≤ (2*K+5)*m+1) (hH : H.loc.card ≤ (2*K+5)*m+1)
    (hbase : discrepancy M (F.conv F) (fun _ => a) ≤ 1 / p^K)
    (hstep : discrepancy M F.step H.step ≤
      20 * p^2 * m * (1 / p^k) + 1 / p^(2 * (k/2))) :
    discrepancy M (H.conv H) (fun _ => a) ≤ 1 / p^(k/2) := by
  have hsize : (F.loc.card + H.loc.card : ℝ) ≤ 16 * K * m := by
    exact_mod_cast (show F.loc.card + H.loc.card ≤ 16*K*m by nlinarith)
  refine (discrepancy_triangle M _ (F.conv F) _).trans ?_
  rw [add_comm, discrepancy_symm M (H.conv H)]
  refine le_trans (add_le_add hbase ((F.conv_lip H M).trans ?_)) (precision_bound hp hK hm hlo hhi)
  exact mul_le_mul hsize hstep (discrepancy_nonneg _ _ _) (by positivity)

end DigitChanges
