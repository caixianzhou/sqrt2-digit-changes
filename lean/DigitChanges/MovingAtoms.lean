import DigitChanges.Separation

noncomputable section
namespace DigitChanges.LocalCount
open Finset PowerSeries

theorem BoundedSet.shift {r m d u : ℕ} {S : Finset ℕ} (h : BoundedSet r m S)
    (hper : period ∣ u) (hu : u ≤ d) :
    BoundedSet r (m+d) (S.image (·+u)) := by
  refine ⟨card_image_le.trans h.1, ?_⟩
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hper, add_zero, Nat.mod_mod]
  exact ⟨(h.2 _ hj).1, Nat.add_le_add (h.2 _ hj).2 hu⟩

theorem BoundedSet.weaken {r m : ℕ} (d : ℕ) {S : Finset ℕ} (h : BoundedSet r m S) :
    BoundedSet r (m+d) S :=
  ⟨h.1,fun _ hi => ⟨(h.2 _ hi).1, (h.2 _ hi).2.trans (Nat.le_add_right _ _)⟩⟩

theorem eval_shift {p : ℝ} {w : ℕ → ℝ} {u : ℕ} (hw : ∀ i, w (i+u) = w i)
    (A : Finset ℕ) : valSum p w (A.image (·+u)) = valSum p w A / p^u := by
  unfold valSum
  rw [sum_image (show Function.Injective (·+u) from fun _ _ h => Nat.add_right_cancel h).injOn,
    sum_div]
  apply sum_congr rfl
  intro i _
  rw [hw, pow_add]
  ring

theorem shifted_bit {A : Finset ℕ} {V : PowerSeries ℤ} (h : ∀ n, coeff n V = bit A n)
    (u n : ℕ) : coeff n (X^u * V) = bit (A.image (·+u)) n := by
  rw [coeff_X_pow_mul', h]
  unfold bit
  by_cases hu : u ≤ n
  · have hi : n ∈ A.image (·+u) ↔ n-u ∈ A := by
      rw [mem_image]
      constructor
      · rintro ⟨i,hi,rfl⟩
        simpa
      · intro hn
        exact ⟨_,hn,by omega⟩
    simp [hu, hi]
  · have hi : n ∉ A.image (·+u) := by
      rw [mem_image]
      rintro ⟨i,_,hi⟩
      omega
    simp [hu,hi]

theorem split_atoms {r m d : ℕ} {p : ℝ} (hp : 5 ≤ p) (hr : 30 < r)
    (hr' : r+30 < period) (w : ℕ → ℝ) (hw : ∀ i, 1/3 ≤ w i ∧ w i ≤ 3*p)
    (hw' : ∀ i u : ℕ, period ∣ u → w (i+u) = w i)
    (I : Finset ℕ) (hI : 40 ≤ I.card) (h0 : 0∈I) (hd : 0<d) (hd' : d∈I)
    (hi : ∀ u∈I, period ∣ u ∧ u ≤ d) (B : ℕ → Finset ℕ) (hb : ∀ u∈I, BoundedSet r m (B u))
    (he : ∀ u∈I, 4 * |(1-1/p^d)*(valSum p w (B 0) - valSum p w (B u)) -
      (1-1/p^u)*(valSum p w (B 0) - valSum p w (B d))| * p^(m+d) < 1) :
    ∃ P Q : Finset ℕ, ∀ u∈I, B u = P ∪ Q.image (·+u) ∧ Disjoint P (Q.image (·+u)) ∧
        valSum p w (B u) = valSum p w P + valSum p w Q / p^u := by
  let V (u : ℕ) : PowerSeries ℤ := mk (bit (B u))
  have hv : ∀ u∈I, BinaryFour (V u) := fun u hu =>
    ⟨B u, (hb _ hu).1, fun _ => coeff_mk _ _⟩
  have hx (u) (hu : u ∈ I) :
      (1-X^d)*(V 0 - V u) = (1-X^u)*(V 0 - V d) := by
    have hs (i : ℕ) := six_cancel hp hr hr' w hw
      ((hb _ hd').weaken d) ((hb _ hu).shift (hi d hd').1 (le_refl d))
      ((hb _ h0).shift (hi u hu).1 (hi u hu).2)
      ((hb _ hu).weaken d) ((hb _ h0).shift (hi d hd').1 (le_refl d))
      ((hb _ hd').shift (hi u hu).1 (hi u hu).2) (by
        simp only [eval_shift (p:=p) (fun i => hw' i d (hi d hd').1),
          eval_shift (p:=p) (fun i => hw' i u (hi u hu).1)]
        convert he u hu using 4; ring) i
    apply PowerSeries.ext
    intro n
    have ht (j v : ℕ) : coeff n (X^j * V v) = bit ((B v).image (·+j)) n :=
      shifted_bit (fun _ => coeff_mk _ _) _ _
    simp only [sub_mul, mul_sub, one_mul, map_sub, ht]
    simp only [V, coeff_mk]
    linear_combination hs n
  obtain ⟨P,Q,⟨A,_,hA⟩,⟨D,_,hD⟩,hs⟩ := split_moving I hI V hd h0 hd' hv hx
  refine ⟨A,D,fun u hu => ?_⟩
  have heq (i : ℕ) : bit (B u) i = bit A i + bit (D.image (·+u)) i := by
    have hn := congrArg (coeff i) (hs _ hu).1
    rw [map_add, shifted_bit (A:=D) hD, hA] at hn
    simpa only [V, coeff_mk, bit] using hn
  have he' : B u = A ∪ D.image (·+u) := by
    ext i
    have hh := heq i
    unfold bit at hh
    rw [mem_union]
    split_ifs at hh <;> first | contradiction | tauto
  have hdisj : Disjoint A (D.image (·+u)) := by
    rw [disjoint_left]
    intro i hi hj
    have hh := heq i
    simp only [bit, ite_eq_left hi, ite_eq_left hj] at hh
    split_ifs at hh <;> omega
  refine ⟨he',hdisj,?_⟩
  rw [he', ← eval_shift (p:=p) (fun i => hw' i u (hi u hu).1)]
  exact sum_union hdisj
end DigitChanges.LocalCount
