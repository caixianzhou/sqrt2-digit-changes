import DigitChanges.Modular
import DigitChanges.Local
import DigitChanges.PathReduction

noncomputable section
namespace DigitChanges
open Finset PowerSeries MeasureTheory
variable {R : Type*} [CommRing R]

def indexed (E : Finset ℕ) (A : PowerSeries R) (x : R) : Jumps R where
  loc := E.image (fun i : ℕ => (i:ℝ))
  weight := fun t => coeff ⌊t⌋₊ A * x^⌊t⌋₊
  nonneg := by
    intro t ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    positivity

theorem index_sum {E : Finset ℕ} {t : ℝ} {N : ℕ} (ht : 0 ≤ t) (hn : ⌊t⌋₊ ≤ N)
    (f : ℕ → R) (hf : ∀ i ≤ N, i ∉ E → f i = 0) :
    (∑ i ∈ E, if (i:ℝ) ≤ t then f i else 0) = ∑ i ∈ range (⌊t⌋₊+1), f i := by
  rw [← sum_filter]
  apply sum_subset
  · intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_floor_iff ht).mpr (mem_filter.mp hi).2))
  intro i hi he
  have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
  exact hf _ (hi'.trans hn) (fun h => he (mem_filter.mpr ⟨h,(Nat.le_floor_iff ht).mp hi'⟩))

theorem step_indexed {E : Finset ℕ} {t : ℝ} {N : ℕ} (ht : 0 ≤ t) (hn : ⌊t⌋₊ ≤ N)
    (A : PowerSeries R) (x : R) (he : ∀ i ≤ N, i ∉ E → coeff i A = 0) :
    (indexed E A x).step t = pref x A ⌊t⌋₊ := by
  simp only [Jumps.step, indexed, sum_image (Nat.cast_injective (R := ℝ)).injOn,
    Nat.floor_natCast]
  exact index_sum ht hn (fun i => coeff i A * x^i) (fun i hi h => by simp [he i hi h])

theorem conv_indexed {E : Finset ℕ} {t : ℝ} {N : ℕ} (ht : 0 ≤ t) (hn : ⌊t⌋₊ ≤ N)
    (A : PowerSeries R) (x : R) (he : ∀ i ≤ N, i ∉ E → coeff i A = 0) :
    (indexed E A x).conv (indexed E A x) t = pref x (A^2) ⌊t⌋₊ := by
  rw [sq, pref_mul, Jumps.conv]
  let F := indexed E A x
  let f := fun i : ℕ => coeff i A * x^i * pref x A (⌊t⌋₊-i)
  have hf : ∀ i ≤ N, i ∉ E → f i = 0 := by
    intro i hi h
    simp [f, he i hi h]
  rw [← index_sum ht hn f hf]
  change (∑ y ∈ E.image (fun i : ℕ => (i:ℝ)), F.weight y * F.step (t-y)) = _
  rw [sum_image (Nat.cast_injective (R := ℝ)).injOn]
  apply sum_congr rfl
  intro i _
  split_ifs with hi
  · have hn' := (Nat.floor_mono (show t - i ≤ t by simp)).trans hn
    rw [step_indexed (sub_nonneg.mpr hi) hn' A x he, Nat.floor_sub_natCast t i]
    simp [F, indexed, f]
  · rw [F.step_neg (sub_neg.mpr (lt_of_not_ge hi)), mul_zero]


omit [CommRing R] in
theorem floor_defect_bound {M c : ℝ} (hc : 1 ≤ c) (S : Finset ℕ) (f g : ℝ → R)
    (h : ∀ t ∈ Set.Icc 0 M, ⌊c*t⌋₊ ∉ S → f t = g t) :
    discrepancy M f g ≤ S.card := by
  have hc' : 0 < c := by linarith
  let U := fun i : ℕ => Set.Ico ((i:ℝ)/c) (((i:ℝ)+1)/c)
  have hsub : bad M f g ⊆ ⋃ i ∈ S, U i := by
    intro t ht
    have ht' : 0 ≤ t := ht.1.1
    have hi : ⌊c*t⌋₊ ∈ S := by
      by_contra hn
      exact ht.2 (h t ht.1 hn)
    refine Set.mem_iUnion₂.mpr ⟨_,hi,?_,?_⟩
    · rw [div_le_iff₀ hc', mul_comm t]
      exact Nat.floor_le (by positivity)
    · rw [lt_div_iff₀ hc', mul_comm t]
      exact Nat.lt_floor_add_one _
  have hfin : volume (⋃ i ∈ S, U i) < ⊤ :=
    measure_biUnion_lt_top S.finite_toSet (fun _ _ => measure_Ico_lt_top)
  apply (measureReal_mono hsub hfin.ne).trans
  apply (measureReal_biUnion_finset_le S U).trans
  calc
    _ ≤ ∑ _ ∈ S, (1:ℝ) := by
      apply sum_le_sum
      intro i _
      unfold U
      rw [Real.volume_real_Ico_of_le (by gcongr; linarith), ← sub_div, add_sub_cancel_left]
      exact (div_le_iff₀ hc').mpr (by simpa)
    _ = _ := by simp

def signedStep (p b N : ℕ) [Fact p.Prime] (d : ℕ → ℤ) :=
  indexed (insert 0 (supportSet d N)) (modSeries p (mk d)) (b:ZMod p)⁻¹

theorem step_support (p N : ℕ) (d : ℕ → ℤ) :
    ∀ i ≤ N, i ∉ insert 0 (supportSet d N) → coeff i (modSeries p (mk d)) = 0 := by
  intro i hi he
  have hd : d i = 0 := by
    simp only [mem_insert, mem_supportSet] at he
    by_contra h
    exact he (by cases i <;> simp [hi,h])
  simp [modSeries, hd]

theorem step_exceptions {p : ℕ} [hp : Fact p.Prime] {b N k : ℕ} (hb : (b : ZMod p) ≠ 0)
    (d : ℕ → ℤ) (a : ℤ) (ha : (a:ZMod p)^k = -1) {M : ℝ} (hM : (p:ℝ)*M ≤ N) :
    let F := signedStep p b N d
    discrepancy M (F.conv F) (fun _ => (a:ZMod p)) ≤ (defects b (mk d ^ 2) (C a) N).card ∧
    discrepancy M (fun t => F.step (p*t)) (fun t => -F.step t) ≤
      (defects b (mk d ^ p) (C (a^k)*mk d) N).card := by
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp.out.pos
  have hpt : ∀ t ∈ Set.Icc (0:ℝ) M, p*t ≤ (N:ℝ) :=
    fun t ht => (mul_le_mul_of_nonneg_left ht.2 (by positivity)).trans hM
  have ht : ∀ t ∈ Set.Icc (0:ℝ) M, t ≤ (N:ℝ) := fun t hu =>
    (le_mul_of_one_le_left hu.1 hp').trans (hpt t hu)
  constructor
  · apply floor_defect_bound (c:=1) le_rfl
    intro t hu hg
    rw [one_mul] at hg
    rw [signedStep, conv_indexed hu.1 (Nat.floor_le_of_le (ht t hu)) _ _ (step_support p N d)]
    exact pref_square hb _ _ (Nat.floor_le_of_le (ht t hu)) hg
  · apply floor_defect_bound hp'
    intro t hu hg
    have hn := Nat.floor_le_of_le (hpt t hu)
    have hp0 : (p:ℝ) ≠ 0 := by linarith
    have hz := pref_prime hb _ _ ha hn hg
    rw [← Nat.floor_div_natCast, mul_div_cancel_left₀ _ hp0] at hz
    rw [signedStep, step_indexed (mul_nonneg (by positivity) hu.1) hn _ _ (step_support p N d),
      step_indexed hu.1 (Nat.floor_le_of_le (ht t hu)) _ _ (step_support p N d)]
    rw [hz, neg_neg]


open Filter Real

/-- Proposition 2.2, stated simultaneously over the admissible primes and
all signed expansions. The two exceptional sets each have size ≤ N^(1/20). -/
theorem modular_steps {b B : ℕ} (hb : 1 < b) {x : ℝ} {a : ℤ} (ha : x^2 = (a:ℝ)) :
    ∀ᶠ N : ℕ in atTop, ∀ d : ℕ → ℤ, (∀ i, |d i| ≤ (B : ℤ)) → Represents b d x →
    (supportSize d N:ℝ) ≤ log N ^ 4 → ∀ p : ℕ, ∀ [Fact p.Prime], 5 ≤ p →
    (p:ℝ) ≤ log N / (100 * log (log N)) → (b:ZMod p) ≠ 0 →
    (a:ZMod p)^((p-1)/2) = -1 →
    let F := signedStep p b N d
    (a:ZMod p) ≠ 0 ∧
    F.loc = (insert 0 (supportSet d N)).image (fun i : ℕ => (i:ℝ)) ∧
    discrepancy ((N:ℝ)^(4/5:ℝ)) (F.conv F) (fun _ => (a:ZMod p)) ≤ (N:ℝ)^(1/20:ℝ) ∧
    discrepancy ((N:ℝ)^(4/5:ℝ)) (fun t => F.step (p*t)) (fun t => -F.step t) ≤
      (N:ℝ)^(1/20:ℝ) := by
  have hlog := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hl := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/5)).bound
    (by norm_num : (0:ℝ) < 1)
  filter_upwards [integer_tails_uniform (B:=B) hb ha,
      (tendsto_log_atTop.comp hlog).eventually (eventually_ge_atTop 1),
      (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually hl, eventually_gt_atTop 1]
      with N hz hll hr hn
  intro d hd hx hD p inst hp hpr hpb hpa
  have hpodd : p = 2*((p-1)/2)+1 := by
    have := (inst.out.odd_of_ne_two (by omega))
    obtain ⟨n,hn'⟩ := this
    omega
  have hk : 1 ≤ (p-1)/2 := by omega
  have hN : 1 < (N:ℝ) := by exact_mod_cast hn
  change 1 ≤ log (log (N:ℝ)) at hll
  have hpN : (p:ℝ) ≤ (N:ℝ)^(1/5:ℝ) := by
    apply hpr.trans
    apply (div_le_self (log_pos hN).le (by linarith : 1 ≤ 100*log (log N))).trans
    simpa only [Real.norm_eq_abs, abs_of_pos (log_pos hN), abs_of_pos
      (Real.rpow_pos_of_pos (zero_lt_one.trans hN) (1/5:ℝ)), one_mul] using hr
  have hM : (p:ℝ)*(N:ℝ)^(4/5:ℝ) ≤ N := by
    apply (mul_le_mul_of_nonneg_right hpN (by positivity : (0:ℝ) ≤ (N:ℝ)^(4/5:ℝ))).trans
    rw [← Real.rpow_add (by positivity : (0:ℝ) < N)]
    norm_num
  have ha0 : (a:ZMod p) ≠ 0 := by
    intro he
    rw [he, zero_pow (by omega : (p-1)/2 ≠ 0)] at hpa
    exact (neg_ne_zero.mpr one_ne_zero) hpa.symm
  obtain ⟨e₁,e₂⟩ := step_exceptions hpb d a hpa hM
  obtain ⟨h₁,h₂⟩ := hz d hd hx hD _ hk (by rw [← hpodd]; exact hpr)
  rw [← hpodd] at h₂
  exact ⟨ha0, rfl, e₁.trans h₁,e₂.trans h₂⟩

end DigitChanges
