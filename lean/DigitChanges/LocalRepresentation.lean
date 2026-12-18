import DigitChanges.LocalPair

/-! The additional representations with the quantitative bounds used in counting. -/

noncomputable section
namespace DigitChanges.Jumps
variable {R : Type*} {F : Jumps R}
    {p A : ℝ} {v a : R} {K k₁ k₂ r : ℕ} {x z : ℝ}

def labelPairs (F : Jumps R) (p : ℝ) :=
  ((F.wide p).filter (fun s => 1/3 ≤ s ∧ s ≤ 3*p)) ×ˢ F.loc

theorem labelPairs_card (F : Jumps R) (p : ℝ) :
    (F.labelPairs p).card ≤ 4*F.loc.card^2 := by
  unfold labelPairs
  rw [Finset.card_product,pow_two,← mul_assoc]
  exact Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans (F.wide_card p))

theorem labelPairs_mem {a : ℝ × ℝ} (ha : a ∈ F.labelPairs p) :
    1/3 ≤ a.1 ∧ a.1 ≤ 3*p ∧ a.2 ∈ F.loc := by
  obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp ha
  exact ⟨(Finset.mem_filter.mp h₁).2.1,(Finset.mem_filter.mp h₁).2.2,h₂⟩

/-- A single record for the sample counting argument. -/
structure Record (F : Jumps R) (p : ℝ) (k₁ k₂ : ℕ) (x : ℝ) (r : ℕ)
    (z : ℝ) (b : ℝ × ℝ) (q : ℤ) : Prop where
  mem : b ∈ F.labelPairs p
  bounds : 1 ≤ b.2 ∧ b.2 ≤ 2*p
  small : p^(-q)*b.2 ≤ 4*p
  near : |b.1 + p^(-q)*b.2 - x| < 1/p^k₁/2
  scale : 1/2 ≤ (b.1+p^(-q)*b.2-x)*p^r ∧ (b.1+p^(-q)*b.2-x)*p^r ≤ 3*p
  gap : 0 < x-b.1 ∧ x-b.1 ≤ p^(-q)*b.2 ∧ p^(-q)*b.2 ≤ 2*(x-b.1)
  window : F.inWindow x (1/p^r) (1/p^k₂) z (b.1+p^(-q)*b.2)

variable [CommRing R] [NoZeroDivisors R]

set_option maxHeartbeats 600000 in
theorem Pattern.representation
    (h : F.Pattern p A v) (hp : 5 ≤ p) (h₂ : (2 : R) ≠ 0) (hA : A ∈ Set.Icc (1 : ℝ) 2)
    (hclear : ∀ y ∈ F.loc, A + clearance F.loc.card ≤ y ∧ y + clearance F.loc.card ≤ p*A)
    (hK : 200 ≤ K) (hk₁ : 16*k₁ ≤ K) (hk₂ : 16*k₂ ≤ K)
    (hd' : 1/p^k₂ ≤ clearance F.loc.card) (hr : r ∈ scales K)
    (hx : x ∈ F.loc) (hrep : ∀ ε ≤ 1/p^k₁, ∑ y ∈ F.block ε x, F.weight y ≠ 0)
    (hgood : ∀ y ∈ F.wide p, ¬ obstructs p k₂ y (x,r))
    (hz : z ∈ (F.coarsen (1/p^k₂)).loc)
    (hbase : discrepancy (10*p^2) ((F.truncated p K v).conv (F.truncated p K v))
         (fun _ => a) ≤ 1 / p^K) :
    ∃ b q, F.Record p k₁ k₂ x r z b q := by
  obtain ⟨s,hs,t,ht,hts,hwin,hfar⟩ := h.window_pair hp h₂ hA hclear hK hk₁ hk₂ hd' hr
    hx hrep hgood hz hbase
  have hp0 : 0 < p := by linarith
  let w := 1/p^r
  have hw : 0 < w := by unfold w; positivity
  have hsm : 40*p*w < 1/p^k₁ := scale_small hp hK hk₁ hr
  have hw' := hsm.trans_le (unit_pow hp k₁)
  obtain ⟨hlo,hhi⟩ := (h.window_geom hp hA hx hz (by positivity) (unit_pow hp k₂)
    hw hw').2.2 _ hwin
  have hxlo : 1 < x := hA.1.trans_lt (h.interior _ hx).1
  have hxhi : x ≤ p*2 := (h.interior _ hx).2.le.trans
    (mul_le_mul_of_nonneg_left hA.2 hp0.le)
  have ht0 := (F.truncated p K v).nonneg _ ht
  have hslo : 1/3 ≤ s := by linarith
  have hshi : s ≤ 3*p := by linarith
  have hcut : cut p K < w/2 := cut_lt_scale hp hK hk₂ hr
  have hsct : cut p K < s := by linarith [mul_le_mul_of_nonneg_right hp hw.le]
  obtain ⟨i,_,u,hu,he⟩ := truncated_source hs hsct
  have hwide : s ∈ F.wide p := by
    rw [he] at hslo hshi ⊢
    exact h.wide_mem hp hA hu hslo hshi
  have hd : 20*p*w < |s-x| :=
    lt_of_not_ge (fun h' => hgood _ hwide ⟨hfar,h'⟩)
  have hpw := mul_pos hp0 hw
  have hsx : 20*p*w < x-s := by
    rcases lt_abs.mp hd with hu|hu <;> linarith
  have htct : cut p K < t := by linarith
  obtain ⟨j,_,y,hy,ey⟩ := truncated_source ht htct
  refine ⟨(s,y),-j,?_⟩
  constructor
  · exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hwide,hslo,hshi⟩,hy⟩
  · obtain ⟨hy₁,hy₂⟩ := h.interior _ hy
    exact ⟨hA.1.trans hy₁.le,by dsimp; linarith [mul_le_mul_of_nonneg_left hA.2 hp0.le]⟩
  · simp only [neg_neg,← ey]
    linarith
  · simp only [neg_neg,← ey]
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  · simp only [neg_neg,← ey]
    constructor
    · apply (div_le_iff₀ (by positivity : 0 < p^r)).mp
      rw [div_right_comm]
      exact hlo
    · apply (le_div_iff₀ (by positivity : 0 < p^r)).mp
      unfold w at hhi
      simpa only [mul_one_div] using hhi
  · simp only [neg_neg,← ey]
    exact ⟨by linarith,by linarith,by linarith⟩
  · simp only [neg_neg,← ey]
    exact hwin

end DigitChanges.Jumps
