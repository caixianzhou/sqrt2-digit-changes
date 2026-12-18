import DigitChanges.SelectionGraph

/-! The strong induction of Sections 4 and 6. The estimates are written in
integer form K^3 ≤ C m^2, with one fixed positive C throughout. The explicit
premises in Reduction concern only smaller precision, representations and
pairing. None contains the desired jump lower bound. -/

namespace DigitChanges
namespace LocalCount

open Finset

/-- Both smaller precisions meet the logarithmic and linear cutoffs uniformly. -/
theorem scale_bounds {K : ℕ} {p : ℝ} (hK : (2000*G)^2 ≤ K) (hp : 5 ≤ p) :
    30 * Real.logb p K + 20 ≤ (↑(K/L) : ℝ) ∧ K/L ≤ K/1000 ∧ 16*(K/1000) ≤ K := by
  refine ⟨?_,Nat.div_le_div_left (by decide) (by decide),by omega⟩
  have hK0 : (0:ℝ) < K := by exact_mod_cast (lt_of_lt_of_le (by decide) hK : 0 < K)
  have hL : (0:ℝ) < L := by exact_mod_cast Lpos
  have hlp : 1/2 ≤ Real.log p := by
    have h := Real.log_le_sub_one_of_pos (by positivity : 0 < p⁻¹)
    rw [Real.log_inv] at h
    have hh := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 5) hp
    rw [one_div p] at hh
    linarith
  have hlog : Real.logb p K ≤ 4*Real.sqrt K-4 := by
    have h := Real.log_le_sub_one_of_pos (by positivity : 0 < Real.sqrt K)
    rw [Real.log_sqrt hK0.le] at h
    have hge : 1 ≤ Real.sqrt K := Real.le_sqrt_of_sq_le
      (by norm_num; exact_mod_cast (le_trans (by decide) hK : 1 ≤ K))
    unfold Real.logb
    apply (div_le_iff₀ (by linarith : 0 < Real.log p)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hlp (by linarith : 0 ≤ 4*Real.sqrt K-4)]
  have hs : 120*(L:ℝ) ≤ Real.sqrt K := Real.le_sqrt_of_sq_le
    (by exact_mod_cast (le_trans (by decide) hK : (120*L)^2 ≤ K))
  have hd : (K:ℝ) < (L:ℝ)*(↑(K/L)+1) := by exact_mod_cast Nat.lt_mul_div_succ K Lpos
  have hh := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg (K:ℝ))
  rw [← pow_two, Real.sq_sqrt hK0.le] at hh
  nlinarith only [hL,hh,hd,mul_le_mul_of_nonneg_left hlog hL.le]

/-- Input from the lower-precision step functions, extra representations
and four-term analysis, before using the induction hypothesis. -/
structure Reduction (P : ℕ → ℕ → Prop) (K m : ℕ) where
  b₁ : ℕ
  b₂ : ℕ
  first : P (K / 1000 / 2) b₁
  second : P (K / L / 2) b₂
  samples : Samples K m b₁ b₂
  geometry : ∀ z ∈ samples.pairs, ∀ r, 30 < r → r+30 < period →
    K ≤ 2*C*period*(residue (samples.selected z) r).card →
    GeometricInput K m r (residue (samples.selected z) r)

/-- The smaller scale k' is large enough to reuse the same induction constant. -/
private theorem compare_counts {K m b k T D : ℕ} (hT : 0 < T)
    (hk : K ≤ T*k) (hi : k^3 ≤ D*b^2) (hcontra : D*m^2 < K^3) :
    m ≤ T^2*b := by
  by_contra! h
  have hh : K^3 ≤ D*m^2 := by
    calc
      _ ≤ (T*k)^3 := Nat.pow_le_pow_left hk _
      _ = T^3*k^3 := by ring
      _ ≤ T^4*(D*b^2) := Nat.mul_le_mul (Nat.pow_le_pow_right hT (by decide)) hi
      _ = D*(T^2*b)^2 := by ring
      _ ≤ D*m^2 := by gcongr
  exact hcontra.not_ge hh

/-- Recover the coefficient inequality required to close the induction. -/
private theorem absorb {K m : ℕ} (hK : 124350*G^3 < K)
    (h : K^6 ≤ G^3*(15*K^5+62160*m*K^4+14040*period*K^3*m^2)) :
    K^3 ≤ 2*G^3*(62160+14040*period)*m^2 := by
  have hK' : 0 < K := lt_of_le_of_lt (Nat.zero_le _) hK
  have hc : K^3 ≤ G^3*(15*K^2+62160*(m*K)+14040*period*m^2) := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < K^3 by positivity)
    convert h using 1 <;> ring
  have hm : m*K ≤ K^2 + m^2 := by
    rw [pow_two,pow_two]
    rcases le_total m K with hmk | hkm
    · exact (Nat.mul_le_mul_right K hmk).trans (Nat.le_add_right _ _)
    · exact (Nat.mul_le_mul_left m hkm).trans (Nat.le_add_left _ _)
  nlinarith only [hc, Nat.mul_le_mul_left (G^3*62160) hm, Nat.mul_le_mul_right (K^2) hK.le]

def threshold (K₀ : ℕ) : ℕ := K₀ + (2000*G)^2 + 124350*G^3

def coefficient (K₀ : ℕ) : ℕ :=
  1 + (threshold K₀)^3 + 2*G^3*(62160+14040*period)

theorem coefficient_pos (K₀ : ℕ) : 0 < coefficient K₀ := by unfold coefficient; omega

theorem integer_induction (P : ℕ → ℕ → Prop) (K₀ : ℕ)
    (positive : ∀ {K m}, 0 < K → P K m → 0 < m)
    (reduce : ∀ {K m}, K₀ ≤ K → (2000*G)^2 ≤ K → m^2 ≤ K^3 → P K m →
      Nonempty (Reduction P K m)) :
    ∀ K m, P K m → K^3 ≤ coefficient K₀*m^2 := by
  intro K
  induction K using Nat.strong_induction_on with
  | h K ih =>
    intro m hP
    by_contra! hcontra
    have hK : 0 < K := by by_contra! hn; interval_cases K; simp at hcontra
    have hm := positive hK hP
    have hK' : threshold K₀ < K := by
      by_contra! hn
      have h₁ : K^3 ≤ coefficient K₀ := (Nat.pow_le_pow_left hn 3).trans
        (by unfold coefficient; omega)
      exact hcontra.not_ge (h₁.trans (Nat.le_mul_of_pos_right _ (by positivity)))
    unfold threshold at hK'
    have hlarge : (2000*G)^2 ≤ K := by omega
    have hm' : m^2 ≤ K^3 :=
      (Nat.le_mul_of_pos_left _ (coefficient_pos K₀)).trans hcontra.le
    obtain ⟨R⟩ := reduce (by omega) hlarge hm' hP
    have h₁ : K ≤ 3000*(K/1000/2) := by
      have : 6000 ≤ K := le_trans (by decide) hlarge
      omega
    have h₂ : K ≤ 3*L*(K/L/2) := by
      have : 6*L ≤ K := le_trans (by decide) hlarge
      unfold L A at *
      omega
    have ha : m ≤ A*R.b₁ := compare_counts (by decide) h₁
      (ih _ (by omega) _ R.first) hcontra
    have hb : m ≤ B*R.b₂ := compare_counts (by decide) h₂
      (ih _ (by unfold L A; omega) _ R.second) hcontra
    obtain ⟨z,hz,hz'⟩ := R.samples.many_shifts (le_trans (by decide) hlarge) hm ha hb
    have hq : ∀ q ∈ R.samples.selected z, q ≤ K := by
      intro q hq'
      have hq'' := (R.samples.selected_mem hq').2.1
      have : 1000 ≤ K := le_trans (by decide) hlarge
      omega
    obtain ⟨r,hr,hr',hres⟩ := separated_residue _ hq (le_trans (by decide) hlarge) hz'
    have hobs := obstruction _ (R.geometry z hz r hr hr' hres)
      (fun q h => ⟨(R.samples.selected_mem (mem_filter.mp h).1).1,
        (R.samples.selected_mem (mem_filter.mp h).1).2.1,(mem_filter.mp h).2⟩)
      hres hlarge hm'
    exact hcontra.not_ge ((absorb (by omega) hobs).trans
      (Nat.mul_le_mul_right _ (by unfold coefficient; omega)))

end LocalCount

open LocalCount

/-- Strong induction with explicitly displayed geometric premises.
The constant depends only on the uniform threshold K₀. -/
theorem local_induction (P : ℕ → ℕ → Prop) (K₀ : ℕ)
    (positive : ∀ {K m}, 0 < K → P K m → 0 < m)
    (reduce : ∀ {K m}, K₀ ≤ K → (2000*G)^2 ≤ K → m^2 ≤ K^3 → P K m →
      Nonempty (Reduction P K m)) :
    ∃ c : ℝ, 0 < c ∧ ∀ K m : ℕ, P K m → c*(K:ℝ)^(3/2:ℝ) ≤ m := by
  have hc : (0 : ℝ) < coefficient K₀ := by exact_mod_cast coefficient_pos K₀
  refine ⟨1 / Real.sqrt (coefficient K₀), by positivity, ?_⟩
  intro K m hP
  have h : (K:ℝ)^3 ≤ (coefficient K₀:ℝ)*(m:ℝ)^2 :=
    by exact_mod_cast integer_induction P K₀ positive reduce K m hP
  have hh := Real.sqrt_le_sqrt h
  rw [Real.sqrt_mul hc.le, Real.sqrt_sq (by positivity : (0:ℝ) ≤ m), Real.sqrt_eq_rpow,
    ← Real.rpow_natCast_mul (by positivity : (0:ℝ) ≤ K)] at hh
  rw [one_div, inv_mul_le_iff₀ (by positivity)]
  convert hh using 2
  norm_num

#print axioms LocalCount.scale_bounds
#print axioms LocalCount.integer_induction
#print axioms local_induction

end DigitChanges
