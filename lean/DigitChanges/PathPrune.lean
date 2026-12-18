import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
Four-prime counting for approximate geometric sequences.  At a branch
we fix one unused prime. A repeated endpoint forces equal cross-products,
hence equal first exponents by the prime divisor property. This yields
disjoint branches without losing a factor of 4!.
-/
namespace DigitChanges

open Finset

/-- A collection of rows of positive indices, with multiplicative distortion
bounded by c along any pair of entries in a row. -/
structure ApproxFamily (P E : Finset ℕ) (B J U : ℕ) (c : ℝ) where
  n : ℕ → Fin B → Fin (J + 1) → ℕ
  hp : ∀ p ∈ P, p.Prime
  bound : ∀ p ∈ P, p ^ J ≤ U
  cpos : 1 ≤ c
  npos : ∀ p ∈ P, ∀ b i, 0 < n p b i
  mem : ∀ p ∈ P, ∀ b i, n p b i ∈ E
  inj : ∀ p ∈ P, ∀ b i b' i', n p b i = n p b' i' → b = b' ∧ i = i'
  mul : ∀ p ∈ P, ∀ b i j, (n p b i : ℝ) * (p : ℝ) ^ j.val ≤
    (n p b j : ℝ) * (p : ℝ) ^ i.val * c

namespace ApproxFamily

variable {P E : Finset ℕ} {B J U : ℕ} {c : ℝ}

/-- The excess of a system of blocks, after allocating M positions per block. -/
def excess {ι : Type} (R : Finset ι) (F : ι → Finset ℕ) (M : ℕ) (T : Finset ℕ) : ℕ :=
  ∑ r ∈ R, ((F r ∩ T).card - M)

/-- Prune points of small degree. Every surviving point belongs to at least
four rows which still contain more than M entries. -/
theorem prune {ι : Type} (R : Finset ι) (F : ι → Finset ℕ) (M : ℕ)
    (T : Finset ℕ) (h : 3 * T.card < excess R F M T) :
    ∃ A ⊆ T, A.Nonempty ∧
      ∀ x ∈ A, 4 ≤ (R.filter (fun r => x ∈ F r ∧ M < (F r ∩ A).card)).card := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    have hne : T.Nonempty := by
      by_contra hef
      rw [Finset.not_nonempty_iff_eq_empty.mp hef] at h
      simp [excess] at h
    by_cases hh : ∀ x ∈ T, 4 ≤ (R.filter (fun r => x ∈ F r ∧ M < (F r ∩ T).card)).card
    · exact ⟨T, Subset.rfl, hne, hh⟩
    push Not at hh
    obtain ⟨x,hx,hsmall⟩ := hh
    let bad := fun r => x ∈ F r ∧ M < (F r ∩ T).card
    have hl : excess R F M T ≤ excess R F M (T.erase x) + (R.filter bad).card := by
      unfold excess
      rw [card_filter, ← sum_add_distrib]
      refine sum_le_sum ?_
      intro r _
      rw [inter_erase]
      by_cases hx' : x ∈ F r
      · rw [card_erase_of_mem (mem_inter.mpr ⟨hx', hx⟩)]
        simp only [hx', true_and]
        split <;> omega
      · simp [hx']
    have h' : 3 * (T.erase x).card < excess R F M (T.erase x) := by
      change (R.filter bad).card < 4 at hsmall
      rw [card_erase_of_mem hx]
      have := card_pos.mpr hne
      omega
    obtain ⟨A, hA, hhA⟩ := ih (T.erase x) (erase_ssubset hx) h'
    exact ⟨A, Subset.trans hA (erase_subset x T), hhA⟩

def row (S : ApproxFamily P E B J U c) (r : ℕ × Fin B) : Finset ℕ :=
  univ.image (S.n r.1 r.2)

theorem row_card (S : ApproxFamily P E B J U c) (r : ℕ × Fin B) (hr : r.1 ∈ P) :
    (S.row r).card = J+1 := by
  have hj : Function.Injective (S.n r.1 r.2) :=
    fun i j eq => (S.inj r.1 hr r.2 i r.2 j eq).2
  simp [row, card_image_of_injective _ hj]

theorem row_subset (S : ApproxFamily P E B J U c) (r : ℕ × Fin B) (hr : r.1 ∈ P) :
    S.row r ⊆ E := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  exact S.mem _ hr _ i

theorem core (S : ApproxFamily P E B J U c) (h : 6 * E.card < P.card*B*(J+1)) :
    ∃ A ⊆ E, A.Nonempty ∧
      ∀ x ∈ A, 4 ≤ ((P ×ˢ (univ : Finset (Fin B))).filter
        (fun r => x ∈ S.row r ∧ J/2 < (S.row r ∩ A).card)).card := by
  let R := P ×ˢ (univ : Finset (Fin B))
  apply prune
  have he : excess R S.row (J/2) E = P.card*B*(J+1-J/2) := by
    unfold excess
    calc
      _ = ∑ _ ∈ R, (J+1-J/2) := by
        apply sum_congr rfl
        intro r hr
        have hr' := (mem_product.mp hr).1
        rw [inter_eq_left.mpr (S.row_subset r hr'), S.row_card r hr']
      _ = _ := by simp [R]
  rw [he]
  have hJ : J+1 ≤ (J+1-J/2) * 2 := by omega
  have hm := Nat.mul_le_mul_left (P.card*B) hJ
  rw [← Nat.mul_assoc] at hm
  omega

/-- Every surviving point admits a choice of row avoiding any three primes.
The premise about rows with a common prime is used at this step. -/
def Fans (S : ApproxFamily P E B J U c) (A : Finset ℕ) : Prop :=
  ∀ x ∈ A, ∀ D : Finset ℕ, D.card < 4 →
    ∃ p ∈ P, p ∉ D ∧ ∃ b i, S.n p b i = x ∧ J/2 < (S.row (p,b) ∩ A).card

theorem fans_of_incidence (S : ApproxFamily P E B J U c)
    (h : 6 * E.card < P.card*B*(J+1)) :
    ∃ A ⊆ E, A.Nonempty ∧ S.Fans A := by
  obtain ⟨A,hA,ha,hd⟩ := S.core h
  refine ⟨A,hA,ha,?_⟩
  intro x hx D hD
  let F := ((P ×ˢ (univ : Finset (Fin B))).filter
        (fun r => x ∈ S.row r ∧ J/2 < (S.row r ∩ A).card))
  have inj : Set.InjOn Prod.fst (↑F : Set (ℕ × Fin B)) := by
    rintro ⟨p,b⟩ hl ⟨p',b'⟩ hr eq
    change p = p' at eq
    subst p'
    have hP : p ∈ P := (mem_product.mp (mem_filter.mp hl).1).1
    obtain ⟨i,_,hi⟩ := mem_image.mp (mem_filter.mp hl).2.1
    obtain ⟨j,_,hj⟩ := mem_image.mp (mem_filter.mp hr).2.1
    have hbb := (S.inj p hP b i b' j (hi.trans hj.symm)).1
    subst b'
    rfl
  have hlt : D.card < (F.image Prod.fst).card := by
    rw [card_image_iff.mpr inj]
    exact hD.trans_le (hd x hx)
  obtain ⟨_,he,hout⟩ := exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨⟨p,b⟩,hr,rfl⟩ := mem_image.mp he
  obtain ⟨hr',hr'',hs⟩ := mem_filter.mp hr
  obtain ⟨i,_,hi⟩ := mem_image.mp hr''
  exact ⟨p,(mem_product.mp hr').1,hout,b,i,hi,hs⟩

end ApproxFamily
end DigitChanges
