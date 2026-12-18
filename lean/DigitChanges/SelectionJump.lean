import DigitChanges.LocalExtra
import Mathlib

/-! Final convolution jump in Section 5. Three complementary pairings are
counted in both orders. All endpoints of the comparison intervals lie
strictly inside the annular gap. -/

namespace DigitChanges.Jumps
open Finset
open scoped Classical
noncomputable section

def cross (L U : ℝ → Prop) (x y : ℝ) : Prop := (L x ∧ U y) ∨ (U x ∧ L y)

variable {R : Type*} [CommRing R] (F : Jumps R)

private theorem cross_mass (L U : ℝ → Prop) (sep : ∀ x ∈ F.loc, L x → U x → False) :
    (∑ x ∈ F.loc, ∑ y ∈ F.loc,
      if cross L U x y then F.weight x * F.weight y else 0) = 2*(F.mass L * F.mass U) := by
  rw [two_mul]
  conv_rhs => rhs; rw [mul_comm]
  simp only [mass,sum_mul,mul_sum,← sum_add_distrib]
  refine sum_congr rfl ?_
  intro x hx
  refine sum_congr rfl ?_
  intro y hy
  have h₁ := sep x hx
  have h₂ := sep y hy
  unfold cross
  split_ifs <;> simp [mul_comm]
  all_goals exfalso; tauto

theorem conv_three (L U : Fin 3 → ℝ → Prop) {a b : ℝ} (hab : a ≤ b)
    (sep : ∀ i x, x ∈ F.loc → L i x → U i x → False)
    (uniq : ∀ x ∈ F.loc, ∀ y ∈ F.loc, ∀ i j,
      cross (L i) (U i) x y → cross (L j) (U j) x y → i = j)
    (cover : ∀ x ∈ F.loc, ∀ y ∈ F.loc,
      x + y ∈ Set.Ioc a b ↔ ∃ i, cross (L i) (U i) x y) :
    F.conv F b - F.conv F a = 2 * ∑ i, F.mass (L i) * F.mass (U i) := by
  rw [conv_double,conv_double,← sum_sub_distrib,mul_sum]
  simp_rw [← F.cross_mass _ _ (sep _)]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl ?_
  intro x hx
  rw [← sum_sub_distrib,sum_comm (s := (univ : Finset (Fin 3)))]
  refine sum_congr rfl ?_
  intro y hy
  have hcov := cover x hx y hy
  by_cases hxy : x+y ∈ Set.Ioc a b
  · obtain ⟨i,hi⟩ := hcov.mp hxy
    rw [sum_eq_single_of_mem i (mem_univ _), ite_eq_left hi, ite_eq_left hxy.2,
      ite_eq_right hxy.1.not_ge, sub_zero]
    exact fun j _ hji => ite_eq_right (fun h => hji (uniq x hx y hy j i h hi))
  · have hzero : ∀ i : Fin 3, ¬ cross (L i) (U i) x y :=
      fun i h => hxy (hcov.mpr ⟨i,h⟩)
    simp only [hzero,↓reduceIte,sum_const_zero]
    simp only [Set.mem_Ioc] at hxy
    split_ifs <;> simp
    all_goals exfalso; grind

/-- A pair of complementary neighbourhoods is represented by L i, U i.
All hypotheses refer directly to jumps, membership or approximation error. -/
theorem pairing_sum [NoZeroDivisors R] (h₂ : (2:R) ≠ 0)
    (L U : Fin 3 → ℝ → Prop) {u : R} {M T η : ℝ}
    (hη : 0 < η) (hl : 0 ≤ T-10*η) (hr : T+10*η ≤ M)
    (hbase : discrepancy M (F.conv F) (fun _ => u) < 9*η)
    (sep : ∀ i x, x ∈ F.loc → L i x → U i x → False)
    (uniq : ∀ x ∈ F.loc, ∀ y ∈ F.loc, ∀ i j,
      cross (L i) (U i) x y → cross (L j) (U j) x y → i = j)
    (inside : ∀ x ∈ F.loc, ∀ y ∈ F.loc, ∀ i, cross (L i) (U i) x y → |x+y-T| ≤ η)
    (cover : ∀ x ∈ F.loc, ∀ y ∈ F.loc, |x+y-T| ≤ 10*η → ∃ i, cross (L i) (U i) x y) :
    F.mass (L 0)*F.mass (U 0) + F.mass (L 1)*F.mass (U 1) +
      F.mass (L 2)*F.mass (U 2) = 0 := by
  obtain ⟨a,ha,ea⟩ := exists_agree hl (by linarith : T-η ≤ M)
    (hbase.trans_le (by linarith))
  obtain ⟨b,hb,eb⟩ := exists_agree (by linarith : 0 ≤ T+η) hr
    (hbase.trans_le (by linarith))
  have hc : ∀ x ∈ F.loc, ∀ y ∈ F.loc,
      x+y ∈ Set.Ioc a b ↔ ∃ i, cross (L i) (U i) x y := by
    intro x hx y hy
    constructor
    · intro h
      exact cover x hx y hy (abs_le.mpr ⟨by linarith [ha.1,h.1],by linarith [hb.2,h.2]⟩)
    · rintro ⟨i,hi⟩
      have ht := abs_le.mp (inside x hx y hy i hi)
      exact ⟨by linarith [ha.2],by linarith [hb.1]⟩
  have hh := F.conv_three L U (by linarith [ha.2,hb.1] : a ≤ b) sep uniq hc
  rw [ea,eb,sub_self] at hh
  simpa only [Fin.sum_univ_three] using (mul_eq_zero.mp hh.symm).resolve_left h₂

def closePair (η : ℝ) (f : Fin 3 → Bool → ℝ) (b : Bool) (i : Fin 3) (x : ℝ) : Prop :=
  |x - f i b| < η/1000

def recovered (η : ℝ) (f : Fin 3 → Bool → ℝ) (x y : ℝ) : Prop :=
  ∃ i, ∃ b : Bool, |x - f i b| ≤ 35*η ∧ |y - f i (!b)| ≤ 35*η

/-- From the separated pair centers, exclusion of the bad annuli and
the geometric recovery of all sorted pairs to the required identity. -/
theorem pairing_of_recovery [NoZeroDivisors R] (h₂ : (2:R) ≠ 0)
    (f : Fin 3 → Bool → ℝ) {u : R} {M T η : ℝ}
    (hη : 0 < η) (hl : 0 ≤ T-10*η) (hr : T+10*η ≤ M)
    (hbase : discrepancy M (F.conv F) (fun _ => u) < 9*η)
    (sep : ∀ i j b c, i ≠ j ∨ b ≠ c → 2*η < |f i b - f j c|)
    (sums : ∀ i, f i false + f i true = T)
    (annuli : ∀ i b x, x ∈ F.loc → |x - f i b| ≤ 1000*η → |x - f i b| < η/1000)
    (cover : ∀ x ∈ F.loc, ∀ y ∈ F.loc, y ≤ x → |x+y-T| ≤ 10*η → recovered η f x y) :
    let W := fun i b => F.mass (closePair η f b i)
    W 0 false * W 0 true + W 1 false * W 1 true + W 2 false * W 2 true = 0 := by
  have unique {x : ℝ} {i j b c} (hx : closePair η f b i x) (hy : closePair η f c j x) :
      ¬ (i ≠ j ∨ b ≠ c) := by
    intro h
    have hh := sep _ _ _ _ h
    have ha := abs_lt.mp hx
    have hb := abs_lt.mp hy
    exact hh.not_ge (abs_le.mpr ⟨by linarith,by linarith⟩)
  have inside {i x y} (hx : closePair η f false i x) (hy : closePair η f true i y) :
      |x+y-T| ≤ η := by
    have hh := sums i
    have ha := abs_lt.mp hx
    have hb := abs_lt.mp hy
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hsorted : ∀ x ∈ F.loc, ∀ y ∈ F.loc, y ≤ x → |x+y-T| ≤ 10*η →
      ∃ i, cross (closePair η f false i) (closePair η f true i) x y := by
    intro x hx y hy hyx hxy
    obtain ⟨i,b,ha,hb⟩ := cover x hx y hy hyx hxy
    have ha' := annuli i b x hx (by linarith)
    have hb' := annuli i (!b) y hy (by linarith)
    refine ⟨i,?_⟩
    cases b
    · exact Or.inl ⟨ha',hb'⟩
    · exact Or.inr ⟨ha',hb'⟩
  refine F.pairing_sum h₂ (closePair η f false) (closePair η f true)
    hη hl hr hbase (fun _ _ _ hx hy => unique hx hy (Or.inr (by decide))) ?_ ?_ ?_
  · intro x _ y _ i j hi hj
    by_contra hn
    rcases hi with ⟨h₁,_⟩ | ⟨h₁,_⟩ <;> rcases hj with ⟨h₂',_⟩ | ⟨h₂',_⟩ <;>
      exact unique h₁ h₂' (Or.inl hn)
  · intro x _ y _ i hi
    rcases hi with ⟨h₁,h₂'⟩ | ⟨h₁,h₂'⟩
    · exact inside h₁ h₂'
    · rw [add_comm]
      exact inside h₂' h₁
  · intro x hx y hy hxy
    rcases le_total y x with hl' | hr'
    · exact hsorted x hx y hy hl' hxy
    · rw [add_comm] at hxy
      obtain ⟨i,hi⟩ := hsorted y hy x hx hr' hxy
      refine ⟨i,?_⟩
      unfold cross at *
      tauto

#print axioms conv_three
#print axioms pairing_of_recovery

end
end DigitChanges.Jumps
