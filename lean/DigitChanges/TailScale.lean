import DigitChanges.Tails
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

noncomputable section
namespace DigitChanges
open Filter Real

theorem tail_scale (C : ℝ) (hc : 0 < C) :
    ∀ᶠ N : ℕ in atTop, ∀ D r : ℕ, (D:ℝ) ≤ log N ^ 4 →
      (r:ℝ) ≤ log N / (100 * log (log N)) →
      (C * (1 + D)) ^ r ≤ (N:ℝ) ^ (1/20:ℝ) := by
  have h := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h.eventually (eventually_ge_atTop 2), h.eventually
    (eventually_ge_atTop (2*C)), eventually_gt_atTop 0] with N hN hC hpos
  change 2 ≤ log N at hN
  change 2*C ≤ log N at hC
  intro D r hD hr
  have hl : 0 < log N := by linarith
  have hll : 0 < log (log N) := log_pos (by linarith)
  have hz : C * (1 + D) ≤ log N ^ 5 := by
    have h1 := one_le_pow₀ (n:=4) (show 1 ≤ log N by linarith)
    calc
      _ ≤ C * (2 * log N ^ 4) := by gcongr; linarith
      _ = (2*C) * log N ^ 4 := by ring
      _ ≤ log N * log N ^ 4 := by gcongr
      _ = _ := by ring
  have hr' := (le_div_iff₀ (by positivity : 0 < 100 * log (log N))).mp hr
  apply (pow_le_pow_left₀ (by positivity) hz r).trans
  rw [← log_le_log_iff (by positivity) (by positivity), log_pow, log_pow, log_rpow (by positivity)]
  push_cast
  linarith

theorem integer_tails_uniform {b B : ℕ} (hb : 1 < b)
    {x : ℝ} {a : ℤ} (ha : x^2 = (a:ℝ)) :
    ∀ᶠ N : ℕ in atTop, ∀ d : ℕ → ℤ, (∀ i, |d i| ≤ (B : ℤ)) → Represents b d x →
    (supportSize d N:ℝ) ≤ log N ^ 4 → ∀ k : ℕ, 1 ≤ k →
    ((2*k+1 : ℕ):ℝ) ≤ log N / (100 * log (log N)) →
    ((defects b (PowerSeries.mk d ^ 2) (PowerSeries.C a) N).card:ℝ) ≤ (N:ℝ)^(1/20:ℝ) ∧
    ((defects b (PowerSeries.mk d ^ (2*k+1))
      (PowerSeries.C (a^k) * PowerSeries.mk d) N).card:ℝ) ≤ (N:ℝ)^(1/20:ℝ) := by
  filter_upwards [tail_scale (tailConstant B x) (by unfold tailConstant; positivity)]
    with N hs
  intro d hd hx hD k hk hr
  obtain ⟨h₂,hp⟩ := defect_bounds hb hd hx ha N
  exact ⟨h₂.trans (hs _ 2 hD (le_trans (by exact_mod_cast (by omega : 2 ≤ 2*k+1)) hr)),
    (hp k).trans (hs _ _ hD hr)⟩

end DigitChanges
