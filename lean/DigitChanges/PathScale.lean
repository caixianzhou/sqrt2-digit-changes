import DigitChanges.Paths
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.FieldSimp

/-!
The scale and error estimates used to specialize four-prime counting to the
geometric sequences of Section 7. We use the convenient distortion
1 + 4ε, valid when 0 ≤ ε ≤ 1/2.
-/
noncomputable section
namespace DigitChanges
open Filter

/-- Data of the selected geometric sequences. For a fixed prime, every
point in every selected row has a different underlying integer index. -/
structure GeometricRows (P E : Finset ℕ) (B J : ℕ) (ε : ℝ) where
  n : ℕ → Fin B → Fin (J+1) → ℕ
  τ : ℕ → Fin B → ℝ
  δ : ℕ → Fin B → Fin (J+1) → ℝ
  hp : ∀ p ∈ P, p.Prime
  scale : ∀ p ∈ P, ∀ b, 0 < τ p b
  err : ∀ p ∈ P, ∀ b i, |δ p b i| ≤ ε
  geom : ∀ p ∈ P, ∀ b i, (n p b i:ℝ) = τ p b * (p:ℝ)^i.val * (1 + δ p b i)
  mem : ∀ p ∈ P, ∀ b i, n p b i ∈ E
  inj : ∀ p ∈ P, ∀ b i b' i', n p b i = n p b' i' → b = b' ∧ i = i'

namespace GeometricRows
variable {P E : Finset ℕ} {B J U : ℕ} {ε : ℝ}

def toApproxFamily (S : GeometricRows P E B J ε) (he : 0 ≤ ε) (he' : ε ≤ 1/2)
    (hb : ∀ p ∈ P, p^J ≤ U) : ApproxFamily P E B J U (1 + 4*ε) where
  n := S.n
  hp := S.hp
  bound := hb
  cpos := by linarith
  npos := by
    intro p hp b i
    have hi := (abs_le.mp (S.err p hp b i)).1
    have hp' := (S.hp p hp).pos
    have hs := S.scale p hp b
    have hd : 0 < 1 + S.δ p b i := by linarith
    have : 0 < (S.n p b i:ℝ) := by rw [S.geom p hp]; positivity
    exact_mod_cast this
  mem := S.mem
  inj := S.inj
  mul := by
    intro p hp b i j
    have hi := (abs_le.mp (S.err p hp b i)).2
    have hj := (abs_le.mp (S.err p hp b j)).1
    have hd : 1 + S.δ p b i ≤ (1 + S.δ p b j) * (1 + 4*ε) := by
      calc
        _ ≤ 1 + ε := by linarith
        _ ≤ (1 - ε) * (1 + 4*ε) := by nlinarith
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hs := S.scale p hp b
    rw [S.geom p hp b i, S.geom p hp b j]
    calc
      _ = (S.τ p b * (p:ℝ)^i.val * (p:ℝ)^j.val) * (1 + S.δ p b i) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hd (by positivity)
      _ = _ := by ring

private theorem square_gap {x a b : ℝ} (h1 : 1 ≤ x) (ha : x ≤ a)
    (hb : x - 1 ≤ b) : x^2 - 1 ≤ b * (a + 1) := by
  rw [show x^2 - 1 = (x-1)*(x+1) by ring]
  exact mul_le_mul hb (by linarith) (by linarith) (by linarith)

/-- A uniform absolute constant for all eight distortion factors. -/
theorem eighth_gap (he : 0 ≤ ε) (he' : ε ≤ 1/2) :
    (1 + 4*ε)^8 - 1 ≤ 13120 * ε := by
  let x := 1 + 4 * ε
  have h1 : 1 ≤ x := by dsimp [x]; linarith
  have h3 : x ≤ 3 := by dsimp [x]; linarith
  have h2 := square_gap h1 h3 (show x - 1 ≤ 4*ε by dsimp [x]; linarith)
  have h4 := square_gap (one_le_pow₀ (n:=2) h1)
    (pow_le_pow_left₀ (zero_le_one.trans h1) h3 2) h2
  rw [← pow_mul] at h4
  have h8 := square_gap (one_le_pow₀ (n:=4) h1)
    (pow_le_pow_left₀ (zero_le_one.trans h1) h3 4)
    h4
  change x^8 - 1 ≤ _
  linarith only [h8]

end GeometricRows

namespace PathScale

def R (N : ℕ) : ℝ := Real.log N
def L (N : ℕ) : ℝ := Real.log (R N)
def H (N : ℕ) : ℝ := R N / L N
def J (N : ℕ) : ℕ := ⌊H N / 10000⌋₊
def B (κ : ℝ) (N : ℕ) : ℕ := ⌊κ * H N * Real.sqrt (H N)⌋₊
def U (N : ℕ) : ℕ := ⌊(N:ℝ) ^ (1/10000:ℝ)⌋₊
def ε (N : ℕ) : ℝ := (N:ℝ) ^ (-(1/500:ℝ))

/-- These elementary inequalities all hold eventually for fixed κ > 0. -/
structure Large (κ : ℝ) (N : ℕ) : Prop where
  pos : 1 < (N:ℝ)
  loglog : 1 ≤ L N
  scale : 40000 ≤ H N
  rows : 1 ≤ κ * H N * Real.sqrt (H N)
  gap : 13120 < (N:ℝ) ^ (3/2500:ℝ)

theorem large_eventually {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ N : ℕ in atTop, Large κ N := by
  have hn : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hr : Tendsto R atTop atTop := Real.tendsto_log_atTop.comp hn
  have hl : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp hr
  have hh : Tendsto H atTop atTop := by
    apply ((Real.tendsto_exp_div_pow_atTop 1).comp hl).congr'
    filter_upwards [hr.eventually (eventually_gt_atTop 0)] with N hR
    simp [H, L, Real.exp_log hR]
  have hgap := (tendsto_rpow_atTop (show 0 < (3/2500:ℝ) by norm_num)).comp hn
  filter_upwards [hn.eventually (eventually_gt_atTop 1), tendsto_atTop.mp hl 1,
    tendsto_atTop.mp hh 40000, tendsto_atTop.mp hh (1 / κ),
    hgap.eventually (eventually_gt_atTop 13120)] with N hn' hl' hh' hrow hg
  refine ⟨hn',hl',hh',?_,hg⟩
  have h1 : 1 ≤ κ * H N := by
    rw [mul_comm]; exact (div_le_iff₀ hκ).mp hrow
  exact one_le_mul_of_one_le_of_one_le h1 (Real.one_le_sqrt.mpr (by linarith))

namespace Large
variable {κ : ℝ} {N p : ℕ} (h : Large κ N)
include h

theorem Rpos : 0 < R N := Real.log_pos h.pos

theorem Lpos : 0 < L N := zero_lt_one.trans_le h.loglog

theorem Hpos : 0 < H N := div_pos h.Rpos h.Lpos

theorem epsSmall : ε N ≤ 1 / 2 := by
  have h2 : 2 ≤ (N:ℝ) ^ (1/500:ℝ) := by
    have hg := h.gap
    exact (show 2 ≤ (N:ℝ) ^ (3/2500:ℝ) by linarith).trans
      (Real.rpow_le_rpow_of_exponent_le h.pos.le (by norm_num))
  unfold ε
  rw [Real.rpow_neg (by positivity), ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) h2

/-- All unreduced denominators and numerators from a single row are ≤ U. -/
theorem powBound (hp : p.Prime) (hp' : (p:ℝ) ≤ R N) : p ^ J N ≤ U N := by
  have hpos := hp.pos
  have hn : 0 < (N:ℝ) := zero_lt_one.trans h.pos
  have hlog : Real.log p ≤ L N := Real.log_le_log (by positivity) hp'
  apply Nat.le_floor
  rw [Nat.cast_pow]
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_pow, Real.log_rpow hn]
  calc
    _ ≤ (J N : ℝ) * L N := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)
    _ ≤ (H N / 10000) * L N := mul_le_mul_of_nonneg_right
      (Nat.floor_le (div_nonneg h.Hpos.le (by norm_num))) h.Lpos.le
    _ = _ := by unfold H; rw [div_right_comm,div_mul_cancel₀ _ h.Lpos.ne']; unfold R; ring

/-- Integer separation at the stated exponents 0.0001 and 0.002. -/
theorem separation : (U N : ℝ)^8 * ((1 + 4*ε N)^8 - 1) < 1 := by
  have hn : 0 < (N:ℝ) := zero_lt_one.trans h.pos
  have he : 0 ≤ ε N := by unfold ε; positivity
  have hU : (U N : ℝ) ≤ (N:ℝ) ^ (1/10000:ℝ) := Nat.floor_le (by positivity)
  calc
    _ ≤ ((N:ℝ) ^ (1/10000:ℝ))^8 * (13120 * ε N) :=
      mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hU 8)
        (GeometricRows.eighth_gap he h.epsSmall)
        (sub_nonneg.mpr (one_le_pow₀ (by linarith))) (by positivity)
    _ = 13120 / (N:ℝ) ^ (3/2500:ℝ) := by
      unfold ε
      rw [← Real.rpow_mul_natCast hn.le, mul_left_comm, ← Real.rpow_add hn,
        show (1/10000:ℝ) * (↑(8:ℕ)) + -(1/500:ℝ) = -(3/2500:ℝ) by norm_num,
        Real.rpow_neg hn.le, div_eq_mul_inv 13120]
    _ < _ := (div_lt_one (by positivity)).mpr h.gap

theorem halfLen : H N / 40000 ≤ ((J N / 2 : ℕ) : ℝ) := by
  have hJ : ((J N : ℕ) : ℝ) ≤ ((J N / 2 : ℕ) : ℝ) * 2 + 1 := by
    exact_mod_cast (show J N ≤ (J N / 2)*2 + 1 by omega)
  have hJ' : H N / 10000 < (J N : ℝ) + 1 := Nat.lt_floor_add_one _
  linarith only [h.scale,hJ,hJ']

theorem Bbound : κ * H N * Real.sqrt (H N) / 2 ≤ (B κ N : ℝ) :=
  (Nat.div_two_lt_floor h.rows).le

omit h in
theorem lengthBound : H N / 10000 ≤ (J N : ℝ) + 1 := (Nat.lt_floor_add_one _).le

end Large

/-- Proposition 7.2 with constants, starting directly at the selected rows
of the geometric-sequence lemma. -/
theorem count {κ : ℝ} {N : ℕ} {P E : Finset ℕ} (h : Large κ N)
    (hp : ∀ p ∈ P, (p:ℝ) ≤ R N)
    (S : GeometricRows P E (B κ N) (J N) (ε N)) :
    min (κ / 120000 * P.card * (H N)^2 * Real.sqrt (H N))
      ((H N / 40000)^4) ≤ (E.card:ℝ) := by
  have he : 0 ≤ ε N := by unfold ε; positivity
  have T := S.toApproxFamily he h.epsSmall (fun p hP => h.powBound (S.hp p hP) (hp p hP))
  have hh := h.Hpos
  rcases fourPrimePaths T h.separation with ha | hb
  · apply min_le_of_left_le
    have ha' : (P.card:ℝ) * B κ N * ((J N:ℝ) + 1) ≤ 6 * E.card := by exact_mod_cast ha
    have hmul := mul_le_mul
      (mul_le_mul_of_nonneg_left h.Bbound (Nat.cast_nonneg P.card))
      (Large.lengthBound (N:=N)) (by positivity) (by positivity)
    linarith only [hmul,ha']
  · apply min_le_of_right_le
    exact (pow_le_pow_left₀ (by positivity) h.halfLen 4).trans (by exact_mod_cast hb)

end PathScale
end DigitChanges
