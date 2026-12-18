import DigitChanges.LocalExtra
import DigitChanges.LocalExceptions

/-! Reading off the mass inside an individual fundamental tile above the cutoff. -/

noncomputable section
namespace DigitChanges.Jumps
variable {R ι : Type*} [CommRing R]

open Classical in
theorem mass_collect {s : Finset ι} {f : ι → ℝ} {w : ι → R}
    {hn : ∀ i ∈ s, 0 ≤ f i} (P : ℝ → Prop) :
    (collect s f w hn).mass P = ∑ i ∈ s, if P (f i) then w i else 0 := by
  classical
  have hmap : ∀ i ∈ s, f i ∈ s.image f := fun i hi => Finset.mem_image_of_mem f hi
  rw [← Finset.sum_fiberwise_of_maps_to hmap (fun i => if P (f i) then w i else 0)]
  unfold mass collect
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl ?_
  intro x hx
  have hsum :
      (∑ i ∈ s with f i = x, if P (f i) then w i else 0) =
        if P x then fiberWeight s f w x else 0 := by
    rw [fiberWeight]
    split
    · rename_i h
      exact Finset.sum_congr rfl (fun i hi =>
        ite_eq_left (by rw [(Finset.mem_filter.mp hi).2]; exact h))
    · rename_i h
      exact Finset.sum_eq_zero (fun i hi =>
        ite_eq_right (by rw [(Finset.mem_filter.mp hi).2]; exact h))
  rw [hsum]
  by_cases hw : fiberWeight s f w x = 0 <;> simp [hw]

theorem truncated_source {F : Jumps R} {p t : ℝ} {K : ℕ} {v : R}
    (ht : t ∈ (F.truncated p K v).loc) (hcut : cut p K < t) :
    ∃ i ∈ tiles K, ∃ x ∈ F.loc, t = p^i*x := by
  obtain ⟨o,ho,he⟩ := Finset.mem_image.mp (mem_collect.mp ht).1
  cases o with
  | none => exact (hcut.ne he).elim
  | some a =>
    obtain ⟨hi,hx⟩ := Finset.mem_product.mp (Finset.some_mem_insertNone.mp ho)
    change max (cut p K) (p^a.1*a.2) = t at he
    rcases max_choice (cut p K) (p^a.1*a.2) with e|e
    · exact (hcut.ne (e.symm.trans he)).elim
    · exact ⟨a.1,hi,a.2,hx,he.symm.trans e⟩

theorem tile_separated {p A x y : ℝ} (hp : 1 < p) (hA : 0 < A)
    (hx : x < p*A) (hy : A < y) {i j : ℤ} (h : i < j) : p^i*x < p^j*y := by
  have hp0 : 0 < p := by linarith
  calc
    _ < p^i*(p*A) := mul_lt_mul_of_pos_left hx (by positivity)
    _ = p^(i+1)*A := by rw [zpow_add_one₀ hp0.ne', mul_assoc]
    _ ≤ p^j*A := mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ hp.le (by omega)) hA.le
    _ < p^j*y := mul_lt_mul_of_pos_left hy (by positivity)

theorem tile_unique {p A x y : ℝ} (hp : 1 < p) (hA : 0 < A)
    (hx : A < x ∧ x < p*A) (hy : A < y ∧ y < p*A)
    {i j : ℤ} (he : p^i*x = p^j*y) : i = j ∧ x = y := by
  have e : i = j := by
    rcases lt_trichotomy i j with h|h|h
    · exact (he.not_lt (tile_separated hp hA hx.2 hy.1 h)).elim
    · exact h
    · exact (he.not_gt (tile_separated hp hA hy.2 hx.1 h)).elim
  subst j
  have hp0 : 0 < p := by linarith
  exact ⟨rfl, mul_left_cancel₀ (by positivity : p^i ≠ 0) he⟩

variable {F : Jumps R} {p A : ℝ} {v : R}

theorem Pattern.on_orbit (h : F.Pattern p A v) (hp : 1 < p) (hA : 0 < A)
    {K : ℕ} {j : ℤ} {x : ℝ}
    (ht : p^j*x ∈ (F.truncated p K v).loc)
    (hcut : cut p K < p^j*x) (hx : A < x ∧ x < p*A) : x ∈ F.loc := by
  obtain ⟨i,_,y,hy,he⟩ := truncated_source ht hcut
  rw [(tile_unique hp hA hx (h.interior y hy) he).2]
  exact hy

/-- The mass of any set of jumps scaled to an intact tile carries precisely the expected sign. -/
theorem Pattern.scaled_mass (h : F.Pattern p A v) (hp : 1 < p) (hA : 0 < A)
    {K : ℕ} {j : ℤ} (hj : j ∈ tiles K) (hcut : cut p K ≤ p^j*A)
    {s : Finset ℝ} (hs : s ⊆ F.loc) :
    (F.truncated p K v).mass (fun t => ∃ y ∈ s, t = p^j*y) =
      alt j * ∑ y ∈ s, F.weight y := by
  classical
  have hp0 : 0 < p := by linarith
  have hgt (y : ℝ) (hy : y ∈ s) : cut p K < p^j*y :=
    hcut.trans_lt (mul_lt_mul_of_pos_left (h.interior y (hs hy)).1 (by positivity))
  have hno : ¬ ∃ y ∈ s, cut p K = p^j*y := by
    rintro ⟨y,hy,he⟩
    exact (hgt y hy).ne he
  have hiff (i : ℤ) (x : ℝ) (hx : x ∈ F.loc) :
      (∃ y ∈ s, max (cut p K) (p^i*x) = p^j*y) ↔ i = j ∧ x ∈ s := by
    constructor
    · rintro ⟨y,hy,he⟩
      have e : p^i*x = p^j*y := by
        rcases max_choice (cut p K) (p^i*x) with e|e
        · exact ((hgt y hy).ne (e.symm.trans he)).elim
        · exact e.symm.trans he
      have hf := tile_unique hp hA (h.interior _ hx) (h.interior _ (hs hy)) e
      exact ⟨hf.1, hf.2.symm ▸ hy⟩
    · rintro ⟨rfl,hx'⟩
      exact ⟨x,hx',max_eq_right (hgt x hx').le⟩
  rw [truncated,mass_collect,Finset.sum_insertNone,Finset.sum_product]
  simp only [hno,↓reduceIte,zero_add]
  rw [Finset.sum_eq_single_of_mem j hj]
  · rw [Finset.mul_sum]
    symm
    refine Finset.sum_subset_zero_on_sdiff hs ?_ ?_
    · intro x hx
      obtain ⟨hx,hx'⟩ := Finset.mem_sdiff.mp hx
      simp [hiff j x hx, hx']
    · intro x hx
      simp [hiff j x (hs hx),hx]
  · intro i hi he
    exact Finset.sum_eq_zero fun x hx => by simp [hiff i x hx, he]

end DigitChanges.Jumps
