import DigitChanges.PrimeWeight
import DigitChanges.PrimeScale

/-! Quantitative prime supply for 2u², using only the elementary character
kernel and Chebyshev bounds. No prime number theorem is required. -/
noncomputable section
namespace DigitChanges
namespace PrimeTwo
open Finset Filter

def selected (X M : ℕ) : Finset ℕ := wrong X \ range (M+1)

theorem selected_count (M : ℕ) :
    ∀ᶠ X : ℕ in atTop, (1/200:ℝ) * X ≤ (selected X M).card * Real.log X := by
  have hn : Tendsto (fun X : ℕ => (X:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hsmall := hn.eventually
    ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).bound
      (by norm_num : (0:ℝ)<1/1000))
  filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop ((M+1)^2),hsmall] with X hx hm hs
  have hx0 : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hl := Real.log_natCast_nonneg X
  have hs' : Real.log X ≤ 1/1000 * Real.sqrt X := by
    rw [Real.sqrt_eq_rpow]
    simpa only [Real.norm_eq_abs,abs_of_nonneg hl,abs_of_nonneg
      (Real.rpow_nonneg hx0.le (1/2:ℝ))] using hs
  have hroot : (M:ℝ) + 1 ≤ Real.sqrt X :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast hm)
  have h2 : (1:ℝ)/2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
    rw [Real.log_inv] at h
    norm_num at h
    linarith
  have hcard : (wrong X).card ≤ (selected X M).card + (M+1) := by
    have hh : wrong X ⊆ selected X M ∪ range (M+1) := by
      intro x hx
      by_cases h : x ∈ range (M+1)
      · exact mem_union_right _ h
      exact mem_union_left _ (mem_sdiff.mpr ⟨hx,h⟩)
    simpa using (card_le_card hh).trans (card_union_le _ _)
  have hcard' : ((wrong X).card:ℝ) ≤ (selected X M).card + ((M:ℝ)+1) := by exact_mod_cast hcard
  have hh := mul_le_mul_of_nonneg_left hs' (Real.sqrt_nonneg (X:ℝ))
  rw [← mul_assoc, mul_right_comm,← pow_two,Real.sq_sqrt hx0.le] at hh
  linarith only [hx0, hh, cheby_total hx,mul_le_mul_of_nonneg_left h2 hx0.le,
    mul_le_mul_of_nonneg_right hcard' hl,mul_le_mul_of_nonneg_right hroot hl]

theorem power {p u : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hχ : ch p ≠ 1) (hu : 0 < u) (hup : u < p) :
    (((2*(u:ℤ)^2:ℤ)):ZMod p)^((p-1)/2) = -1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hodd := hp.odd_of_ne_two (by omega)
  have hch : ZMod.χ₈ p = -1 := by
    rw [ZMod.χ₈_nat_eq_if_mod_eight]
    rw [ch,ZMod.χ₈_nat_eq_if_mod_eight] at hχ
    have he := Nat.odd_iff.mp hodd
    split_ifs at hχ ⊢ <;> first | omega | norm_num at hχ
  have h2 := legendreSym.eq_pow p 2
  rw [legendreSym.at_two (by omega),hch] at h2
  have hh : (p-1)/2 = p/2 := by obtain ⟨n,he⟩ := hodd; omega
  have he : 2*((p-1)/2) = p-1 := by obtain ⟨n,he⟩ := hodd; omega
  push_cast at h2 ⊢
  rw [mul_pow,← pow_mul,he,ZMod.pow_card_sub_one_eq_one (cast_nonzero_of_lt hu hup),mul_one,hh]
  exact h2.symm

end PrimeTwo

open PrimeTwo Filter Finset

theorem primeSupply_two {b u : ℕ} (hb : 0 < b) (hu : 0 < u) :
    PrimeSupply b (2*(u:ℤ)^2) := by
  apply supply_of_count
  refine ⟨1/200,by norm_num,?_⟩
  filter_upwards [selected_count (b+u+5)] with X hX
  refine ⟨selected X (b+u+5),hX,?_⟩
  intro p hp
  obtain ⟨hmem,hlarge⟩ := mem_sdiff.mp hp
  obtain ⟨ht,hpr,hχ⟩ := mem_filter.mp hmem
  rw [mem_range] at hlarge
  exact ⟨hpr,by omega,(mem_Ioc.mp ht).2,cast_nonzero_of_lt hb (by omega),
    power hpr (by omega) hχ hu (by omega)⟩

theorem signed_two_of_local (hj : LocalJumpBound) {b u : ℕ} (hb : 1 < b) (hu : 0 < u) :
    SignedBound b ((u:ℝ)*Real.sqrt 2) := by
  refine signed_of_local_and_primes hb ?_ hj (primeSupply_two (by omega) hu)
  rw [mul_pow,Real.sq_sqrt (by norm_num)]
  push_cast
  ring

theorem decimal_of_local (hj : LocalJumpBound) (P : ℕ) (hp : 0 < P) :
    ShiftBound (Real.digits (Int.fract (Real.sqrt 2)) 10) P :=
  decimal_of_signed (fun _ hu => signed_two_of_local hj (by decide) hu) P hp

end DigitChanges
