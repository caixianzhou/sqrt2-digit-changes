import DigitChanges.PathScale
import DigitChanges.Digits

/-!
Precise remaining input for the global deduction. Once the family of
sequences and the prime count are supplied in the sparse case, this file
proves the uniform signed bound and the two digit-change corollaries.
-/
noncomputable section
namespace DigitChanges
open Finset Filter

/-- The actual nonzero positive indices, indexed from 1 through N. -/
def supportSet (d : ℕ → ℤ) (N : ℕ) : Finset ℕ :=
  ((range N).filter (fun i => d (i+1) ≠ 0)).image (fun i => i+1)

@[simp] theorem card_supportSet (d : ℕ → ℤ) (N : ℕ) :
    (supportSet d N).card = supportSize d N :=
  card_image_of_injective _ (fun _ _ h => Nat.add_right_cancel h)

@[simp] theorem mem_supportSet {d : ℕ → ℤ} {N i : ℕ} :
    i ∈ supportSet d N ↔ 1 ≤ i ∧ i ≤ N ∧ d i ≠ 0 := by
  cases i <;> simp [supportSet]

namespace PathScale
variable {N : ℕ} {κ α : ℝ}

def constant (κ α : ℝ) : ℝ := min (κ * α / 120000) ((1 / 40000 : ℝ)^4)

theorem constantPos (hκ : 0 < κ) (hα : 0 < α) : 0 < constant κ α :=
  lt_min (by positivity) (by positivity)

theorem phi_identity (h : Large κ N) : Phi N = H N ^ 3 * Real.sqrt (H N) / L N := by
  have hr := h.Rpos
  have hl := h.Lpos
  change R N ^ 3 * Real.sqrt (R N) / (L N ^ 4 * Real.sqrt (L N)) = _
  unfold H
  rw [Real.sqrt_div hr.le]
  field_simp

theorem phi_nonneg (h : Large κ N) : 0 ≤ Phi N := by
  rw [phi_identity h]
  have := h.Lpos
  have := h.Hpos
  positivity

theorem phi_upper (h : Large κ N) : Phi N ≤ H N ^ 4 := by
  have hh := h.Hpos
  have hs : Real.sqrt (H N) ≤ H N :=
    Real.sqrt_le_iff.mpr ⟨hh.le,by nlinarith [h.scale]⟩
  rw [phi_identity h]
  calc
    _ ≤ (H N)^3 * Real.sqrt (H N) := div_le_self (by positivity) h.loglog
    _ ≤ (H N)^3 * H N := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by ring

theorem phi_fourth (h : Large κ N) :
    constant κ α * Phi N ≤ (H N / 40000)^4 := by
  calc
    _ ≤ (1/40000:ℝ)^4 * H N ^ 4 :=
      mul_le_mul (min_le_right _ _) (phi_upper h) (phi_nonneg h) (by positivity)
    _ = _ := by ring

theorem large_support {E : Finset ℕ} (h : Large κ N) (hE : R N ^ 4 ≤ (E.card:ℝ)) :
    constant κ α * Phi N ≤ (E.card:ℝ) := by
  have hh := h.Hpos
  have hh' : H N ≤ R N := div_le_self h.Rpos.le h.loglog
  exact (phi_fourth h).trans ((pow_le_pow_left₀ (by positivity)
    ((div_le_self hh.le (by norm_num : (1:ℝ) ≤ 40000)).trans hh') 4).trans hE)

theorem small_support {P E : Finset ℕ} (h : Large κ N) (hk : 0 < κ)
    (hP : α * R N / (L N)^2 ≤ (P.card:ℝ)) (hp : ∀ p ∈ P, (p:ℝ) ≤ R N)
    (S : GeometricRows P E (B κ N) (J N) (ε N)) :
    constant κ α * Phi N ≤ (E.card:ℝ) := by
  refine le_trans (le_min ?_ (phi_fourth h)) (count h hp S)
  have hh := h.Hpos
  have hl := h.Lpos
  calc
    _ ≤ (κ * α / 120000) * Phi N := mul_le_mul_of_nonneg_right (min_le_left _ _) (phi_nonneg h)
    _ = κ / 120000 * (α * R N / (L N)^2) * (H N)^2 * Real.sqrt (H N) := by
      rw [phi_identity h]
      unfold H
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hP (by positivity)) (by positivity)) (by positivity)

end PathScale

open PathScale

/-- Uniform existence of the sequences in Lemma 7.1 and a prime set
of the required size in the small-support regime. This is a hypothesis
of the reductions below, not an assertion of existence. -/
def SparseRows (b : ℕ) (ξ : ℝ) : Prop :=
  ∀ M : ℕ, ∃ κ α : ℝ, 0 < κ ∧ 0 < α ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ d : ℕ → ℤ,
    (∀ i, |d i| ≤ (M : ℤ)) →
    (d 0 : ℝ) + (∑' i : ℕ, (d (i+1) : ℝ) * ((b : ℝ)^(i+1))⁻¹) = ξ →
    (supportSize d N : ℝ) ≤ R N ^ 4 →
    ∃ P : Finset ℕ, α * R N / (L N)^2 ≤ (P.card:ℝ) ∧
      (∀ p ∈ P, (p:ℝ) ≤ R N) ∧
      Nonempty (GeometricRows P (supportSet d N) (B κ N) (J N) (ε N))

theorem signed_of_rows {b : ℕ} {ξ : ℝ} (rows : SparseRows b ξ) :
    SignedBound b ξ := by
  intro M
  obtain ⟨κ,α,hκ,hα,N₀,hN⟩ := rows M
  obtain ⟨N₁,hL⟩ := eventually_atTop.mp (large_eventually hκ)
  refine ⟨constant κ α,constantPos hκ hα,max N₀ N₁,?_⟩
  intro N hn d hbd he
  have hl := hL N (le_of_max_le_right hn)
  rw [← card_supportSet]
  rcases le_total (supportSize d N : ℝ) (R N ^ 4) with hs | hs
  · obtain ⟨P,hP,hp,⟨S⟩⟩ := hN N (le_of_max_le_left hn) d hbd he hs
    exact small_support hl hκ hP hp S
  · exact large_support hl (by rwa [card_supportSet])

theorem decimal_of_rows
    (rows : ∀ u : ℕ, 0 < u → SparseRows 10 ((u:ℝ) * Real.sqrt 2))
    (P : ℕ) (hp : 0 < P) :
    ShiftBound (Real.digits (Int.fract (Real.sqrt 2)) 10) P :=
  decimal_of_signed (fun u hu => signed_of_rows (rows u hu)) P hp

theorem quadratic_of_rows {b : ℕ} [NeZero b] (hb : 1 < b) (ξ : ℝ)
    (q a : ℤ) (hq : q ≠ 0) (t Δ : ℕ) (ht : 0 < t)
    (he : (q:ℝ) * ξ - a = (t:ℝ) * Real.sqrt Δ)
    (rows : ∀ u : ℕ, 0 < u → SparseRows b ((u:ℝ) * Real.sqrt Δ))
    (P : ℕ) (hp : 0 < P) :
    ShiftBound (Real.digits (Int.fract ξ) b) P :=
  quadratic_of_signed hb ξ q a hq t Δ ht he (fun u hu => signed_of_rows (rows u hu)) P hp

end DigitChanges
