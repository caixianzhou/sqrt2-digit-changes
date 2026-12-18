import DigitChanges.PathArithmetic

/-!
Four-prime path counting. After pruning, fix one eligible row at each node.
The sets of possible endpoints below distinct next entries are disjoint by
prime divisibility. This eliminates the permutation loss in counting paths.
-/
namespace DigitChanges

open Finset
variable {P E D A : Finset ℕ} {B J U k x y : ℕ} {c : ℝ}

namespace ApproxFamily

/-- An upper envelope for all endpoints with paths from x of length k
avoiding the prime labels in D. -/
noncomputable def targets (A : Finset ℕ) (c : ℝ) (U k : ℕ) (D : Finset ℕ) (x : ℕ) :
    Finset ℕ := by
  classical
  exact A.filter (fun y => Nonempty (PathRatio c U k D x y))

theorem mem_targets : y ∈ targets A c U k D x ↔ y ∈ A ∧ Nonempty (PathRatio c U k D x y) := by
  classical
  exact mem_filter

theorem many_targets (S : ApproxFamily P E B J U c) (hA : S.Fans A)
    (hsep : (U : ℝ)^8 * (c^8 - 1) < 1) (hx : x ∈ A) (hD : D.card + k ≤ 4) :
    (J / 2)^k ≤ (targets A c U k D x).card := by
  induction k generalizing x D with
  | zero =>
    rw [pow_zero]
    exact card_pos.mpr ⟨x, mem_targets.mpr ⟨hx, ⟨PathRatio.nil c U D x⟩⟩⟩
  | succ k ih =>
    obtain ⟨p,hp,hd,b,i,rfl,hb⟩ := hA x hx D (by omega)
    let T := (S.row (p,b) ∩ A).erase (S.n p b i)
    let f := targets A c U k (insert p D)
    have hT : J / 2 ≤ T.card := by
      have hmem : S.n p b i ∈ S.row (p,b) ∩ A :=
        mem_inter.mpr ⟨mem_image.mpr ⟨i,mem_univ _,rfl⟩,hx⟩
      rw [show T = _ from rfl,card_erase_of_mem hmem]
      omega
    have hcol : ∀ z ∈ T, ∃ j, S.n p b j = z := by
      intro z hz
      obtain ⟨j,_,he⟩ := mem_image.mp (mem_inter.mp (mem_erase.mp hz).2).1
      exact ⟨j,he⟩
    have hpair : (↑T : Set ℕ).PairwiseDisjoint f := by
      intro z hz z' hz' hne
      apply disjoint_left.mpr
      intro y hy hy'
      obtain ⟨j,rfl⟩ := hcol z hz
      obtain ⟨j',rfl⟩ := hcol z' hz'
      obtain ⟨W⟩ := (mem_targets.mp hy).2
      obtain ⟨V⟩ := (mem_targets.mp hy').2
      have h := PathRatio.branch_unique S hp hd b i j j' W V (by omega) hsep
      exact hne (congrArg (S.n p b) h)
    have hsub : T.biUnion f ⊆ targets A c U (k+1) D (S.n p b i) := by
      refine biUnion_subset.mpr ?_
      intro z hz y hy
      obtain ⟨j,rfl⟩ := hcol z hz
      obtain ⟨hyA,⟨W⟩⟩ := mem_targets.mp hy
      exact mem_targets.mpr ⟨hyA,⟨PathRatio.step S hp hd b i j W⟩⟩
    have hD' : (insert p D).card + k ≤ 4 := by
      have := card_insert_le p D
      omega
    calc
      _ = (J/2) * (J/2)^k := by rw [pow_succ']
      _ ≤ T.card * (J/2)^k := Nat.mul_le_mul_right _ hT
      _ = ∑ _ ∈ T, (J/2)^k := by simp
      _ ≤ ∑ z ∈ T, (f z).card := sum_le_sum fun z hz =>
        ih (mem_inter.mp (mem_erase.mp hz).2).2 hD'
      _ = (T.biUnion f).card := (card_biUnion hpair).symm
      _ ≤ _ := card_le_card hsub

end ApproxFamily

/-- Finite form of the four-prime count. One of the two incidence bounds
holds with explicit constants. No largeness or implicit error hypotheses. -/
theorem fourPrimePaths (S : ApproxFamily P E B J U c)
    (hsep : (U : ℝ)^8 * (c^8 - 1) < 1) :
    P.card * B * (J+1) ≤ 6 * E.card ∨ (J / 2)^4 ≤ E.card := by
  by_cases h : P.card * B * (J+1) ≤ 6 * E.card
  · exact Or.inl h
  obtain ⟨A,hsub,⟨x,hx⟩,hA⟩ := S.fans_of_incidence (lt_of_not_ge h)
  have hM := S.many_targets hA hsep hx (show (∅ : Finset ℕ).card + 4 ≤ 4 by simp)
  exact Or.inr (hM.trans (card_le_card fun _ hy => hsub (ApproxFamily.mem_targets.mp hy).1))

end DigitChanges
