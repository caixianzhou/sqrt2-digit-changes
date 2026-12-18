import DigitChanges.Digits
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.GCongr

noncomputable section
namespace DigitChanges
open Finset PowerSeries
def cut {R : Type*} [CommRing R] (b : R) (A : PowerSeries R) (n : ℕ) :=
  coeff n (A * mk (fun i => b^i))

theorem cut_mul {R : Type*} [CommRing R] (b : R) (A D : PowerSeries R) (n : ℕ) :
    cut b (A*D) n = ∑ i ∈ range (n+1), coeff i A * cut b D (n-i) := by
  unfold cut
  rw [mul_assoc, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]

theorem cut_eq {R : Type*} [CommRing R] (b : R) (A : PowerSeries R) (n : ℕ) :
    cut b A n = ∑ i ∈ range (n+1), coeff i A * b^(n-i) := by
  rw [cut, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_mk]

def remn (b : ℕ) (A : PowerSeries ℤ) (x : ℝ) (n : ℕ) : ℝ :=
  (b:ℝ)^n * x - cut (b:ℤ) A n

theorem remn_mul (b : ℕ) (A D : PowerSeries ℤ) (x y : ℝ) (n : ℕ) :
    remn b (A*D) (x*y) n = remn b A x n * y +
      ∑ i ∈ range (n+1), ((coeff i A : ℤ) : ℝ) * remn b D y (n-i) := by
  simp only [remn, cut_mul, Int.cast_sum, Int.cast_mul]
  rw [cut_eq]
  push_cast
  simp only [mul_sub, sub_mul, sum_sub_distrib, sum_mul, mul_assoc]
  ring

theorem triangle_sum_le (f g : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) (N : ℕ) :
    (∑ n ∈ range (N+1), ∑ i ∈ range (n+1), f i * g (n-i)) ≤
    (∑ i ∈ range (N+1), f i) * (∑ j ∈ range (N+1), g j) := by
  let S := (range (N+1)).sigma (fun n => range (n+1))
  let h : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun a => (a.2, a.1-a.2)
  have hi : Set.InjOn h S := by
    rintro ⟨x,i⟩ hx ⟨y,j⟩ hy heq
    simp only [SetLike.mem_coe, S, mem_sigma, mem_range] at hx hy
    simp only [h, Prod.mk.injEq] at heq
    obtain rfl := heq.1
    have : x = y := by omega
    subst y
    rfl
  have hs : S.image h ⊆ (range (N+1)) ×ˢ (range (N+1)) := by
    intro z hz
    obtain ⟨⟨n,i⟩,hn,rfl⟩ := mem_image.mp hz
    simp only [S, mem_sigma, mem_range] at hn
    simp only [h, mem_product, mem_range]
    omega
  rw [sum_mul_sum, sum_sigma' (σ := fun _ => ℕ), ← sum_product']
  have hh := sum_le_sum_of_subset_of_nonneg (f := fun a => f a.1 * g a.2) hs
    (fun i _ _ => mul_nonneg (hf _) (hg _))
  rw [sum_image hi] at hh
  exact hh

def errSum (b : ℕ) (A : PowerSeries ℤ) (x : ℝ) (N : ℕ) :=
  ∑ n ∈ range (N+1), |remn b A x n|

def mass (A : PowerSeries ℤ) (N : ℕ) :=
  ∑ i ∈ range (N+1), |((coeff i A : ℤ) : ℝ)|

theorem errSum_mul (b : ℕ) (A D : PowerSeries ℤ) (x y : ℝ) (N : ℕ) :
    errSum b (A*D) (x*y) N ≤
      errSum b A x N * |y| + mass A N * errSum b D y N := by
  unfold errSum mass
  apply le_trans _ (add_le_add le_rfl
    (triangle_sum_le _ _ (fun _ => abs_nonneg _) (fun _ => abs_nonneg _) N))
  rw [sum_mul, ← sum_add_distrib]
  apply sum_le_sum
  intro n _
  rw [remn_mul]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  apply add_le_add le_rfl
  simpa only [abs_mul] using (abs_sum_le_sum_abs
    (fun i => ((coeff i A : ℤ) : ℝ) * remn b D y (n-i)) (range (n+1)))


theorem cut_succ {R : Type*} [CommRing R] (b : R) (A : PowerSeries R) (n : ℕ) :
    cut b A (n+1) = b * cut b A n + coeff (n+1) A := by
  rw [cut_eq, sum_range_succ, cut_eq, mul_sum, Nat.sub_self, pow_zero, mul_one]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rw [Nat.succ_sub (Nat.le_of_lt_succ (mem_range.mp hi)), pow_succ]
  ring

theorem remn_succ (b : ℕ) (A : PowerSeries ℤ) (x : ℝ) (n : ℕ) :
    remn b A x (n+1) = (b:ℝ) * remn b A x n - (coeff (n+1) A : ℤ) := by
  unfold remn
  rw [cut_succ, pow_succ]
  push_cast
  ring

theorem bd_digit {d : ℕ → ℤ} {B : ℕ} (h : ∀ i, |d i| ≤ (B : ℤ)) (i : ℕ) :
    |(d i : ℝ)| ≤ (B:ℝ) := by exact_mod_cast h i

def Represents (b : ℕ) (d : ℕ → ℤ) (x : ℝ) : Prop :=
  (d 0 : ℝ) + (∑' i : ℕ, (d (i+1) : ℝ) * ((b : ℝ)^(i+1))⁻¹) = x

theorem remn_series {b B : ℕ} (hb : 1 < b) {d : ℕ → ℤ} (hd : ∀ i, |d i| ≤ (B : ℤ))
    {x : ℝ} (hx : Represents b d x) (n : ℕ) :
    remn b (mk d) x n =
      ∑' i : ℕ, (d (i+n+1) : ℝ) * ((b:ℝ)⁻¹)^(i+1) := by
  have hb' : 1 < (b:ℝ) := by exact_mod_cast hb
  have hpos : 0 < (b:ℝ) := by linarith
  have hs : Summable (fun i : ℕ => (d (i+1) : ℝ) * ((b:ℝ)⁻¹)^(i+1)) := by
    apply Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (by positivity : 0 ≤ (b:ℝ)⁻¹)
          (inv_lt_one_of_one_lt₀ hb')).mul_left ((B:ℝ) * (b:ℝ)⁻¹))
    intro i
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < ((b:ℝ)⁻¹)^(i+1)),
      pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_right (bd_digit hd _) (by positivity)
  induction n with
  | zero =>
    simp only [remn, cut_eq, Nat.zero_add, sum_range_one, coeff_mk, pow_zero, Nat.zero_sub, mul_one,
      one_mul, add_zero, inv_pow]
    unfold Represents at hx
    linarith
  | succ n ih =>
    rw [remn_succ, ih, coeff_mk]
    have hn := (summable_nat_add_iff n).mpr hs
    have hn' := hn.mul_left ((b:ℝ)^n)
    have heq : (fun i => (b:ℝ)^n * ((d (i+n+1):ℝ) * ((b:ℝ)⁻¹)^(i+n+1))) =
        (fun i => (d (i+n+1) : ℝ) * ((b:ℝ)⁻¹)^(i+1)) := by
      funext i
      rw [show i+n+1 = (i+1)+n by omega, pow_add, inv_pow, inv_pow]
      field_simp
    change Summable (fun i => (b:ℝ)^n * ((d (i+n+1):ℝ) * ((b:ℝ)⁻¹)^(i+n+1))) at hn'
    rw [heq] at hn'
    rw [hn'.tsum_eq_zero_add, zero_add, zero_add, pow_one, mul_add, ← tsum_mul_left]
    have he : (b:ℝ) * ((d (n+1):ℝ) * (b:ℝ)⁻¹) = d (n+1) := by field_simp
    rw [he, add_sub_cancel_left]
    apply tsum_congr
    intro i
    rw [show i+1+n = i+(n+1) by omega, pow_succ]
    field_simp


theorem remn_le {b B : ℕ} (hb : 1 < b) {d : ℕ → ℤ} (hd : ∀ i, |d i| ≤ (B : ℤ))
    {x : ℝ} (hx : Represents b d x) (n : ℕ) :
    |remn b (mk d) x n| ≤ (B:ℝ) := by
  have hb' : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hpos : 0 < (b:ℝ) := by linarith
  let f := fun i : ℕ => (d (i+n+1) : ℝ) * ((b:ℝ)⁻¹)^(i+1)
  let g := fun i : ℕ => ((B:ℝ) * (1/2)) * ((1:ℝ)/2)^i
  have hs : Summable g := (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1:ℝ)/2)
        (by norm_num)).mul_left _
  have hfg : ∀ i, ‖f i‖ ≤ g i := by
    intro i
    unfold f g
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < ((b:ℝ)⁻¹)^(i+1)),
      mul_assoc, ← pow_succ']
    gcongr
    · exact bd_digit hd _
    · rw [← one_div]
      gcongr
  have hf : Summable (fun i => ‖f i‖) := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hfg hs
  rw [remn_series hb hd hx, ← Real.norm_eq_abs]
  apply (norm_tsum_le_tsum_norm hf).trans
  apply (hf.tsum_le_tsum hfg hs).trans
  unfold g
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  exact le_of_eq (by ring)

theorem digit_mass_le {B : ℕ} {d : ℕ → ℤ} (hd : ∀ i, |d i| ≤ (B : ℤ)) (N : ℕ) :
    mass (mk d) N ≤ (B:ℝ) * (1 + supportSize d N) := by
  simp only [mass, coeff_mk, sum_range_succ']
  have hs : (∑ i ∈ range N, |(d (i+1) : ℝ)|) ≤ (supportSize d N : ℝ) * B := by
    rw [← sum_filter_of_ne (p := fun i => d (i+1) ≠ 0) (by
      intro i hi h h'
      exact h (by simp [h']))]
    apply (sum_le_sum (fun i _ => bd_digit hd (i+1))).trans
    simp [supportSize]
  nlinarith [bd_digit hd 0]

theorem errSum_digit_le {b B : ℕ} (hb : 1 < b) {d : ℕ → ℤ} (hd : ∀ i, |d i| ≤ (B : ℤ))
    {x : ℝ} (hx : Represents b d x) (N : ℕ) :
    errSum b (mk d) x N ≤ (3*B:ℝ) * (1 + supportSize d N) := by
  let f := fun n => |remn b (mk d) x n|
  have hstep : ∀ n : ℕ, 2*f n ≤ f (n+1) + |(d (n+1):ℝ)| := by
    intro n
    have hb' : (2:ℝ) ≤ b := by exact_mod_cast hb
    apply (mul_le_mul_of_nonneg_right hb' (abs_nonneg _)).trans
    have hz := remn_succ b (mk d) x n
    rw [coeff_mk] at hz
    rw [← abs_of_nonneg (Nat.cast_nonneg b : (0:ℝ) ≤ b), ← abs_mul,
      ← sub_add_cancel ((b:ℝ) * remn b (mk d) x n) (d (n+1):ℝ), ← hz]
    exact abs_add_le _ _
  have ht := sum_le_sum (s := range N) (fun n _ => hstep n)
  rw [← mul_sum, sum_add_distrib] at ht
  have hm := digit_mass_le hd N
  simp only [mass, coeff_mk, sum_range_succ'] at hm
  change (∑ i ∈ range (N+1), f i) ≤ _
  have hf : f N ≤ B := remn_le hb hd hx N
  have hsum : (∑ i ∈ range (N+1), f i) = (∑ i ∈ range N, f (i+1)) + f 0 :=
    sum_range_succ' _ _
  rw [sum_range_succ] at hsum ⊢
  have h0 : 0 ≤ f 0 := abs_nonneg _
  nlinarith [abs_nonneg (d 0 : ℝ), mul_nonneg (Nat.cast_nonneg B : (0:ℝ) ≤ B)
    (Nat.cast_nonneg (supportSize d N))]


theorem errSum_pow {b : ℕ} {A : PowerSeries ℤ} {x L : ℝ} {N : ℕ}
    (hl : |x| ≤ L) (he : errSum b A x N + mass A N ≤ L) (r : ℕ) :
    errSum b (A^r) (x^r) N ≤ L^r := by
  have hL := (abs_nonneg x).trans hl
  have hm : 0 ≤ mass A N := sum_nonneg fun _ _ => abs_nonneg _
  have ha : 0 ≤ errSum b A x N := sum_nonneg fun _ _ => abs_nonneg _
  induction r with
  | zero => simp [errSum, remn, cut]
  | succ r ih =>
    rw [pow_succ', pow_succ' x, pow_succ' L]
    apply (errSum_mul _ _ _ _ _ _).trans
    rw [abs_pow]
    calc
      _ ≤ errSum b A x N * L^r + mass A N * L^r := by gcongr
      _ = (errSum b A x N + mass A N) * L^r := by ring
      _ ≤ _ := by gcongr

def defects (b : ℕ) (A D : PowerSeries ℤ) (N : ℕ) : Finset ℕ :=
  (range (N+1)).filter fun n => cut (b:ℤ) A n ≠ cut (b:ℤ) D n

theorem defects_le (b : ℕ) (A D : PowerSeries ℤ) (x : ℝ) (N : ℕ) :
    ((defects b A D N).card:ℝ) ≤ errSum b A x N + errSum b D x N := by
  unfold errSum
  rw [← sum_add_distrib]
  calc
    _ = ∑ _n ∈ defects b A D N, (1:ℝ) := by simp
    _ ≤ ∑ n ∈ defects b A D N, (|remn b A x n| + |remn b D x n|) := by
      apply sum_le_sum
      intro n hn
      have hne : cut (b:ℤ) A n ≠ cut (b:ℤ) D n := (mem_filter.mp hn).2
      have hz : 1 ≤ |cut (b:ℤ) D n - cut (b:ℤ) A n| :=
        Int.one_le_abs (sub_ne_zero.mpr hne.symm)
      have hreal : (1:ℝ) ≤ |remn b A x n - remn b D x n| := by
        rw [remn, remn, sub_sub_sub_cancel_left]
        exact_mod_cast hz
      exact hreal.trans (abs_sub _ _)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun _ _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)

theorem errSum_const (b N : ℕ) (a : ℤ) :
    errSum b (C a) a N = 0 := by
  simp [errSum, remn, cut, mul_comm]

theorem errSum_C_mul (b N : ℕ) (a : ℤ) (A : PowerSeries ℤ) (x : ℝ) :
    errSum b (C a * A) ((a:ℝ) * x) N = |(a:ℝ)| * errSum b A x N := by
  unfold errSum
  rw [mul_sum]
  apply sum_congr rfl
  intro n _
  rw [← abs_mul]
  congr 1
  simp only [remn, cut, mul_assoc, coeff_C_mul, Int.cast_mul]
  ring


def tailConstant (B : ℕ) (x : ℝ) := 2 * (1 + 4*(B:ℝ) + |x|)

theorem integer_tails {b B : ℕ} (hb : 1 < b) {d : ℕ → ℤ} (hd : ∀ i, |d i| ≤ (B : ℤ))
    {x : ℝ} (hx : Represents b d x) {a : ℤ} (ha : x^2 = (a:ℝ)) (N : ℕ) :
    let A := mk d
    let Z := tailConstant B x * (1 + (supportSize d N:ℝ))
    errSum b (A^2) (x^2) N + errSum b (C a) (x^2) N ≤ Z^2 ∧
    ∀ k : ℕ, errSum b (A^(2*k+1)) (x^(2*k+1)) N +
      errSum b (C (a^k) * A) (x^(2*k+1)) N ≤ Z^(2*k+1) := by
  let A := mk d
  let L := (1+4*(B:ℝ)+|x|) * (1 + (supportSize d N:ℝ))
  have hd0 : 0 ≤ (supportSize d N:ℝ) := by positivity
  have hl : |x| ≤ L := by
    unfold L
    exact le_mul_of_one_le_right (by positivity) (by linarith) |>.trans' (by linarith)
  have hL : 0 ≤ L := (abs_nonneg _).trans hl
  have he : errSum b A x N + mass A N ≤ L := by
    unfold L A
    apply (add_le_add (errSum_digit_le hb hd hx N) (digit_mass_le hd N)).trans
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith [abs_nonneg x]
  have hdg : errSum b A x N ≤ L :=
    (le_add_of_nonneg_right (sum_nonneg fun i _ => abs_nonneg _ : 0 ≤ mass A N)).trans he
  have hz : tailConstant B x * (1 + (supportSize d N:ℝ)) = 2*L := by
    unfold tailConstant L
    rw [mul_assoc]
  dsimp only
  rw [hz]
  constructor
  · have ht : errSum b (C a) (x^2) N = 0 := ha.symm ▸ errSum_const b N a
    rw [ht, add_zero]
    exact (errSum_pow hl he 2).trans (by gcongr; linarith)
  intro k
  have hr : errSum b (C (a^k) * A) (x^(2*k+1)) N ≤ L^(2*k+1) := by
    rw [pow_succ, pow_mul, ha, ← Int.cast_pow, errSum_C_mul, Int.cast_pow, ← ha,
      ← pow_mul, abs_pow, pow_succ]
    gcongr
    exact sum_nonneg fun _ _ => abs_nonneg _
  apply (add_le_add (errSum_pow hl he (2*k+1)) hr).trans
  rw [← two_mul, mul_pow (2:ℝ) L]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact le_self_pow₀ (by norm_num) (by omega)

theorem defect_bounds {b B : ℕ} (hb : 1 < b) {d : ℕ → ℤ} (hd : ∀ i, |d i| ≤ (B : ℤ))
    {x : ℝ} (hx : Represents b d x) {a : ℤ} (ha : x^2 = (a:ℝ)) (N : ℕ) :
    let A := mk d
    let Z := tailConstant B x * (1 + (supportSize d N:ℝ))
    ((defects b (A^2) (C a) N).card:ℝ) ≤ Z^2 ∧
    ∀ k : ℕ, ((defects b (A^(2*k+1)) (C (a^k) * A) N).card:ℝ) ≤ Z^(2*k+1) := by
  obtain ⟨h₂,hp⟩ := integer_tails hb hd hx ha N
  exact ⟨(defects_le _ _ _ (x^2) _).trans h₂,fun k =>
    (defects_le _ _ _ (x^(2*k+1)) _).trans (hp k)⟩

end DigitChanges
