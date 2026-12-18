import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic

namespace DigitChanges
open Finset PowerSeries

def BinaryFour (A : PowerSeries ℤ) : Prop :=
  ∃ S : Finset ℕ, S.card ≤ 4 ∧ ∀ i, coeff i A = if i ∈ S then 1 else 0

namespace Moving

noncomputable def supp (A : PowerSeries ℤ) (n : ℕ) : Finset ℕ :=
  (range n).filter (fun i => coeff i A ≠ 0)

@[simp] theorem mem_supp {A : PowerSeries ℤ} {i n : ℕ} :
    i ∈ supp A n ↔ i < n ∧ coeff i A ≠ 0 := by simp [supp]

theorem binary_bd {A : PowerSeries ℤ} (h : BinaryFour A) (n : ℕ) :
    (supp A n).card ≤ 4 := by
  obtain ⟨S,hS,e⟩ := h
  apply le_trans _ hS
  apply card_le_card
  intro i hi
  by_contra hn
  exact (mem_supp.mp hi).2 (by rw [e, ite_eq_right hn])

theorem binary_value {A : PowerSeries ℤ} (h : BinaryFour A) (n : ℕ) :
    coeff n A = 0 ∨ coeff n A = 1 := by
  obtain ⟨S,_,e⟩ := h
  rw [e]
  split_ifs <;> simp


/-- Count overlap incidences by the ordered pair of preimage and target.
A prefix suffices, even when finite support has yet to be proved. -/
theorem overlap (I : Finset ℕ) (Q : PowerSeries ℤ) (n : ℕ) :
    (∑ u ∈ I, (supp Q n ∩ supp (X^u * Q) n).card) ≤ (supp Q n).card^2 := by
  rw [← card_sigma, sq, ← card_product]
  apply card_le_card_of_injOn (fun (a : Σ _ : ℕ, ℕ) => (a.2,a.2-a.1))
  · rintro ⟨u,i⟩ h
    simp only [mem_coe, mem_sigma, mem_inter, mem_supp, coeff_X_pow_mul'] at h
    obtain ⟨-,⟨hn,hq⟩,_,hz⟩ := h
    split_ifs at hz with hu
    · exact mem_product.mpr ⟨mem_supp.mpr ⟨hn,hq⟩,mem_supp.mpr ⟨lt_of_le_of_lt (Nat.sub_le i u) hn,hz⟩⟩
    · contradiction
  · rintro ⟨u,i⟩ h ⟨v,j⟩ h' he
    simp only [mem_coe, mem_sigma, mem_inter, mem_supp, coeff_X_pow_mul'] at h h'
    simp only [Prod.mk.injEq] at he
    by_cases hu : u ≤ i
    · by_cases hv : v ≤ j
      · obtain rfl := he.1
        have : u = v := by omega
        subst v
        rfl
      · simp [hv] at h'
    · simp [hu] at h

theorem short_prefix (I : Finset ℕ) (hI : 40 ≤ I.card)
    (V : ℕ → PowerSeries ℤ) (h₀ : 0 ∈ I) (hV : ∀ u ∈ I, BinaryFour (V u))
    (Q : PowerSeries ℤ)
    (hs : ∀ u ∈ I, V u = V 0 - Q + X^u * Q) (n : ℕ) :
    (supp Q n).card ≤ 11 := by
  have h12 : ∀ m : ℕ, (supp Q m).card ≠ 12 := by
    intro m hm
    have he : ∀ u ∈ I, 4 ≤ (supp Q m ∩ supp (X^u * Q) m).card := by
      intro u hu
      have sub : supp Q m ⊆ (supp (V 0) m ∪ supp (V u) m) ∪
          (supp Q m ∩ supp (X^u * Q) m) := by
        intro i hi
        by_cases hz : coeff i (V 0) = 0
        · by_cases hv : coeff i (V u) = 0
          · apply mem_union_right
            apply mem_inter.mpr
            refine ⟨hi,mem_supp.mpr ⟨(mem_supp.mp hi).1,?_⟩⟩
            intro hq
            have h := congrArg (coeff i) (hs u hu)
            simp only [map_add,map_sub,hz,hv,hq,zero_sub,add_zero] at h
            exact (mem_supp.mp hi).2 (by omega)
          · exact mem_union_left _ (mem_union_right _ (mem_supp.mpr ⟨(mem_supp.mp hi).1,hv⟩))
        · exact mem_union_left _ (mem_union_left _ (mem_supp.mpr ⟨(mem_supp.mp hi).1,hz⟩))
      have hb := (card_le_card sub).trans (card_union_le _ _)
      have hc := card_union_le (supp (V 0) m) (supp (V u) m)
      have h0 := binary_bd (hV _ h₀) m
      have hu' := binary_bd (hV _ hu) m
      omega
    have hc := (sum_le_sum he).trans (overlap I Q m)
    rw [hm, sum_const, smul_eq_mul] at hc
    omega
  induction n with
  | zero => simp [supp]
  | succ n ih =>
    have he : supp Q (n+1) ⊆ insert n (supp Q n) := by
      intro i hi
      simp only [mem_insert,mem_supp] at hi ⊢
      omega
    have hb := (card_le_card he).trans (card_insert_le _ _)
    have := h12 (n+1)
    omega

theorem parts_binary (I : Finset ℕ) (hI : 40 ≤ I.card)
    (V : ℕ → PowerSeries ℤ) (h₀ : 0 ∈ I) (hV : ∀ u ∈ I, BinaryFour (V u))
    (Q : PowerSeries ℤ) (hs : ∀ u ∈ I, V u = V 0 - Q + X^u * Q) :
    (∀ n, coeff n (V 0 - Q) = 0 ∨ coeff n (V 0 - Q) = 1) ∧
    (∀ n, coeff n Q = 0 ∨ coeff n Q = 1) := by
  have hq := short_prefix I hI V h₀ hV Q hs
  constructor
  · intro n
    have h : ∃ u ∈ I, coeff n (X^u * Q) = 0 := by
      by_contra! he
      have hi : I ⊆ (supp Q (n+1)).image (fun i => n-i) := by
        intro u hu
        have hh := he u hu
        rw [coeff_X_pow_mul'] at hh
        split_ifs at hh with hc
        · exact mem_image.mpr ⟨n-u,mem_supp.mpr ⟨by omega,hh⟩,by omega⟩
        · contradiction
      have hc := ((card_le_card hi).trans card_image_le).trans (hq (n+1))
      omega
    obtain ⟨u,hu,hz⟩ := h
    have hv := binary_value (hV u hu) n
    rw [hs u hu, map_add, hz, add_zero] at hv
    exact hv
  · intro n
    let m := n + I.sup id + 1
    have h : ∃ u ∈ I, coeff (n+u) (V 0 - Q) = 0 := by
      by_contra! he
      have hi : I.image (fun u => n+u) ⊆ supp (V 0) m ∪ supp Q m := by
        intro i hi
        obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
        have hu' : u ≤ I.sup id := le_sup (f := id) hu
        have hn : n+u < m := by unfold m; omega
        have hz := he u hu
        rw [map_sub] at hz
        simp only [mem_union, mem_supp]
        omega
      have hc := (card_le_card hi).trans (card_union_le _ _)
      rw [card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h)] at hc
      have h1 := binary_bd (hV _ h₀) m
      have h2 := hq m
      omega
    obtain ⟨u,hu,hz⟩ := h
    have hv := binary_value (hV u hu) (n+u)
    rw [hs u hu, map_add, hz, zero_add, coeff_X_pow_mul] at hv
    exact hv

theorem sub_binary {A B : PowerSeries ℤ} (hA : BinaryFour A)
    (h : ∀ n, coeff n B = 0 ∨ coeff n B = 1)
    (hs : ∀ n, coeff n A = 0 → coeff n B = 0) : BinaryFour B := by
  obtain ⟨S,hc,hS⟩ := hA
  refine ⟨S.filter (fun i => coeff i B ≠ 0), (card_filter_le _ _).trans hc,?_⟩
  intro n
  by_cases hn : n ∈ S
  · simp only [mem_filter,hn,true_and]
    rcases h n with h|h <;> simp [h]
  · have hh := hs n (by simp [hS,hn])
    simp [hh,hn]
end Moving

open Moving in
/-- Splitting a moving four-position sum. Apply separately to the two
coordinates. Initially Q is a formal power series. Bounded support is a
consequence of the coefficient equations, not a premise. -/
theorem split_moving (I : Finset ℕ) (hI : 40 ≤ I.card)
    (V : ℕ → PowerSeries ℤ) {d : ℕ} (hd : 0 < d) (h₀ : 0 ∈ I) (_hd' : d ∈ I)
    (hV : ∀ u ∈ I, BinaryFour (V u))
    (he : ∀ u ∈ I, (1-X^d)*(V 0 - V u) = (1-X^u)*(V 0 - V d)) :
    ∃ P Q : PowerSeries ℤ, BinaryFour P ∧ BinaryFour Q ∧
      ∀ u ∈ I, V u = P + X^u * Q ∧ ∀ n, coeff n P = 0 ∨ coeff n (X^u*Q) = 0 := by
  have hu : IsUnit (1-X^d : PowerSeries ℤ) := by
    rw [isUnit_iff_constantCoeff]
    simp [hd.ne']
  obtain ⟨Q,hQ⟩ : (1-X^d) ∣ (V 0 - V d) := hu.dvd
  have hs (u) (h : u ∈ I) : V u = V 0 - Q + X^u * Q := by
    have hz := he u h
    rw [hQ, mul_left_comm] at hz
    have hr := hu.mul_left_cancel hz
    linear_combination -hr
  obtain ⟨hp,hq⟩ := parts_binary I hI V h₀ hV Q hs
  have h0 (n : ℕ) (hn : coeff n (V 0) = 0) :
      coeff n (V 0 - Q) = 0 ∧ coeff n Q = 0 := by
    have h1 := hp n
    rw [map_sub] at h1 ⊢
    have h2 := hq n
    omega
  refine ⟨V 0 - Q, Q, sub_binary (hV _ h₀) hp (fun n h => (h0 n h).1),
    sub_binary (hV _ h₀) hq (fun n h => (h0 n h).2), fun u h => ⟨hs u h,?_⟩⟩
  intro n
  have hv := binary_value (hV _ h) n
  rw [hs u h, map_add] at hv
  have he' : coeff n (X^u*Q) = 0 ∨ coeff n (X^u*Q) = 1 := by
    rw [coeff_X_pow_mul']
    split_ifs
    · exact hq _
    · exact Or.inl rfl
  have hp' := hp n
  omega
end DigitChanges
