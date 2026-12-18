import DigitChanges.TailScale
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.FieldTheory.Finite.Basic

noncomputable section
namespace DigitChanges
open PowerSeries Finset

def pref {R : Type*} [CommRing R] (x : R) (A : PowerSeries R) (n : ℕ) :=
  ∑ i ∈ range (n+1), coeff i A * x^i

theorem norm_cut {R : Type*} [Field R] {b : R} (hb : b ≠ 0)
    (A : PowerSeries R) (n : ℕ) :
    cut b A n = b^n * pref b⁻¹ A n := by
  rw [cut_eq, pref, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [pow_sub₀ _ hb (Nat.le_of_lt_succ (mem_range.mp hi)), inv_pow]
  ring

def modSeries (p : ℕ) (A : PowerSeries ℤ) : PowerSeries (ZMod p) :=
  PowerSeries.map (Int.castRingHom (ZMod p)) A

theorem mod_cut (p b : ℕ) (A : PowerSeries ℤ) (n : ℕ) :
    ((cut (b:ℤ) A n : ℤ) : ZMod p) = cut (b:ZMod p) (modSeries p A) n := by
  simp only [cut_eq, modSeries, coeff_map, Int.coe_castRingHom]
  push_cast
  rfl

theorem pref_pow {p : ℕ} [hp : Fact p.Prime] (A : PowerSeries (ZMod p)) (x : ZMod p)
    (n : ℕ) : pref x (A^p) n = pref x A (n/p) := by
  have hp0 := hp.out.pos
  have he (i : ℕ) : coeff i (A^p) = if p ∣ i then coeff (i/p) A else 0 := by
    rw [← map_frobenius_expand p hp0.ne', coeff_map, frobenius_def, ZMod.pow_card,
      coeff_expand]
  unfold pref
  simp only [he, ite_mul, zero_mul, ← sum_filter]
  refine sum_bij' (fun i _ => i/p) (fun j _ => j*p) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [mem_filter, mem_range, Nat.lt_succ_iff] at hi ⊢
    exact Nat.div_le_div_right hi.1
  · intro j hj
    simp only [mem_filter, mem_range, Nat.lt_succ_iff] at hj ⊢
    exact ⟨(Nat.le_div_iff_mul_le hp0).mp hj, dvd_mul_left _ _⟩
  · intro i hi
    exact Nat.div_mul_cancel (mem_filter.mp hi).2
  · intro j _
    exact Nat.mul_div_cancel _ hp0
  · intro i hi
    have h := Nat.div_mul_cancel (mem_filter.mp hi).2
    congr 1
    calc
      x^i = x^(i/p*p) := by rw [h]
      _ = x^(i/p) := by rw [mul_comm, pow_mul, ZMod.pow_card]

theorem pref_of_good {p : ℕ} [Fact p.Prime] {b N n : ℕ} (hb : (b : ZMod p) ≠ 0)
    (A D : PowerSeries ℤ) (hn : n ≤ N) (hg : n ∉ defects b A D N) :
    pref (b:ZMod p)⁻¹ (modSeries p A) n = pref (b:ZMod p)⁻¹ (modSeries p D) n := by
  have he : cut (b:ℤ) A n = cut (b:ℤ) D n := by
    by_contra h
    exact hg (mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩)
  have hz := congrArg (fun z : ℤ => (z:ZMod p)) he
  rw [mod_cut, mod_cut, norm_cut hb, norm_cut hb] at hz
  exact mul_left_cancel₀ (pow_ne_zero _ hb) hz

theorem pref_square {p : ℕ} [Fact p.Prime] {b N n : ℕ} (hb : (b : ZMod p) ≠ 0)
    (A : PowerSeries ℤ) (a : ℤ) (hn : n ≤ N) (hg : n ∉ defects b (A^2) (C a) N) :
    pref (b:ZMod p)⁻¹ ((modSeries p A)^2) n = (a:ZMod p) := by
  have hz := pref_of_good hb _ _ hn hg
  simp only [modSeries, map_pow, PowerSeries.map_C, Int.coe_castRingHom] at hz
  unfold modSeries
  rw [hz]
  simp only [pref, coeff_C, ite_mul, zero_mul]
  simp

theorem pref_prime {p : ℕ} [Fact p.Prime] {b N n k : ℕ} (hb : (b : ZMod p) ≠ 0)
    (A : PowerSeries ℤ) (a : ℤ) (ha : (a:ZMod p)^k = -1) (hn : n ≤ N)
    (hg : n ∉ defects b (A^p) (C (a^k) * A) N) :
    pref (b:ZMod p)⁻¹ (modSeries p A) (n/p) =
    -pref (b:ZMod p)⁻¹ (modSeries p A) n := by
  have hz := pref_of_good hb _ _ hn hg
  unfold modSeries at hz
  rw [map_pow, map_mul, PowerSeries.map_C] at hz
  simp only [Int.coe_castRingHom, Int.cast_pow, ha] at hz
  rw [← pref_pow, modSeries, hz]
  simp [pref]

theorem pref_mul {R : Type*} [CommRing R] (x : R) (A D : PowerSeries R) (n : ℕ) :
    pref x (A*D) n = ∑ i ∈ range (n+1), (coeff i A * x^i) * pref x D (n-i) := by
  induction n with
  | zero => simp [pref]
  | succ n ih =>
    have hstep (m : ℕ) (B : PowerSeries R) :
        pref x B (m+1) = pref x B m + coeff (m+1) B * x^(m+1) := sum_range_succ _ _
    rw [hstep, ih, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_mul]
    rw [sum_range_succ (n:=n+1) (f:=fun i => coeff i A * coeff (n+1-i) D * x^(n+1)),
      sum_range_succ (n:=n+1), ← add_assoc, ← sum_add_distrib]
    congr 1
    · apply sum_congr rfl
      intro i hi
      have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
      rw [Nat.succ_sub hi', hstep]
      have he : x^(n+1) = x^i * x^(n-i+1) := by rw [← pow_add]; congr 1; omega
      rw [he]
      ring
    · simp [pref, mul_comm, mul_left_comm]
end DigitChanges
