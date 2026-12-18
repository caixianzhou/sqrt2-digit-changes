import Mathlib
import FourAtom

/-!
# Six labelled positions avoiding forbidden subsets

The finite selection estimate of Lemma 6.3 is proved for arbitrary oriented edge
sets, with no assumption that the three initial edges are different. Both bad
pairs and bad quadruples are *unordered* finite subsets. The polynomial
certificate is only used after counting all valid ordered triples.
-/

namespace DigitChanges
open Finset
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Record three oriented edges in order. -/
def edgeSlots {E : Finset (V × V)} (a : Fin 3 → ↥E) : Fin 6 → V :=
  ![(a 0).val.1, (a 0).val.2, (a 1).val.1, (a 1).val.2,
    (a 2).val.1, (a 2).val.2]

omit [Fintype V] [DecidableEq V] in
private theorem edgeSlots_inj (E : Finset (V × V)) :
    Function.Injective (edgeSlots (E := E)) := by
  intro a b h
  funext i
  apply Subtype.ext
  fin_cases i
  · exact Prod.ext (congrFun h 0) (congrFun h 1)
  · exact Prod.ext (congrFun h 2) (congrFun h 3)
  · exact Prod.ext (congrFun h 4) (congrFun h 5)

/-- The six positions carrying the labels of a vertex tuple. -/
def slotValues (f : Fin 6 → V) : Finset V := univ.image f

omit [Fintype V] in
private theorem mem_values (f : Fin 6 → V) (i : Fin 6) :
    f i ∈ slotValues f := mem_image.mpr ⟨i, mem_univ _, rfl⟩

omit [DecidableEq V] in
/-- Tuples determined by their entries outside a set of slots. -/
private theorem outside_bound (T : Finset (Fin 6 → V)) (s : Finset (Fin 6))
    (uniq : ∀ f ∈ T, ∀ g ∈ T, (∀ i ∉ s, f i = g i) → f = g) :
    T.card ≤ Fintype.card V ^ (6 - s.card) := by
  let r : (Fin 6 → V) → (↥(sᶜ) → V) := fun f i => f i.val
  have inj : Set.InjOn r (T : Set (Fin 6 → V)) := by
    intro f hf g hg h
    exact uniq f hf g hg fun i hi => congrFun h ⟨i, mem_compl.mpr hi⟩
  have h := card_le_card_of_injOn (s := T) (t := univ) r (fun _ _ => mem_univ _) inj
  simpa only [card_univ, Fintype.card_fun, Fintype.card_coe, card_compl, Fintype.card_fin]
    using h

private def repetitions (V : Type*) [Fintype V] [DecidableEq V] : Finset (Fin 6 → V) :=
  univ.filter fun f => ¬Function.Injective f

private theorem repetitions_bound (V : Type*) [Fintype V] [DecidableEq V] :
    (repetitions V).card ≤ 15 * Fintype.card V ^ 5 := by
  let I := {x : Fin 6 × Fin 6 // x.1 < x.2}
  let T (x : I) := (univ : Finset (Fin 6 → V)).filter fun f => f x.val.1 = f x.val.2
  have hs : repetitions V ⊆ univ.biUnion T := by
    intro f hf
    have hn : ¬Function.Injective f := (mem_filter.mp hf).2
    unfold Function.Injective at hn
    push Not at hn
    obtain ⟨i, j, h, ne⟩ := hn
    rcases ne.lt_or_gt with hij | hji
    · exact mem_biUnion.mpr ⟨⟨(i,j), hij⟩, mem_univ _, mem_filter.mpr ⟨mem_univ _, h⟩⟩
    · exact mem_biUnion.mpr ⟨⟨(j,i), hji⟩, mem_univ _, mem_filter.mpr ⟨mem_univ _, h.symm⟩⟩
  have hI : Fintype.card I = 15 := by decide
  refine (card_le_card hs).trans ?_
  rw [← hI, ← card_univ]
  apply card_biUnion_le_card_mul
  intro x _
  have h : 6 - ({x.val.1} : Finset (Fin 6)).card = 5 := by simp
  rw [← h]
  apply outside_bound
  intro f hf g hg heq
  funext i
  by_cases hi : i = x.val.1
  · subst i
    exact (mem_filter.mp hf).2.trans
      ((heq x.val.2 (by simpa using x.property.ne')).trans (mem_filter.mp hg).2.symm)
  · exact heq i (by simpa using hi)

private def hitting (S : Finset V) : Finset (Fin 6 → V) :=
  univ.filter fun f => S ⊆ slotValues f

private theorem hitting_bound (S : Finset V) :
    (hitting S).card ≤ Nat.descFactorial 6 S.card * Fintype.card V ^ (6 - S.card) := by
  let T (e : ↥S ↪ Fin 6) :=
    (univ : Finset (Fin 6 → V)).filter fun f => ∀ a : ↥S, f (e a) = a.val
  have hs : hitting S ⊆ univ.biUnion T := by
    intro f hf
    have hS : S ⊆ slotValues f := (mem_filter.mp hf).2
    have hx : ∀ a : ↥S, ∃ i, f i = a.val := by
      intro a
      obtain ⟨i, _, hi⟩ := mem_image.mp (hS a.property)
      exact ⟨i, hi⟩
    choose e he using hx
    have inj : Function.Injective e := by
      intro a b h
      exact Subtype.ext ((he a).symm.trans ((congrArg f h).trans (he b)))
    exact mem_biUnion.mpr ⟨⟨e,inj⟩, mem_univ _, mem_filter.mpr ⟨mem_univ _, he⟩⟩
  have hI : (univ : Finset (↥S ↪ Fin 6)).card = Nat.descFactorial 6 S.card := by simp
  refine (card_le_card hs).trans ?_
  rw [← hI]
  apply card_biUnion_le_card_mul
  intro e _
  let J := univ.image e
  have hc : J.card = S.card := by
    rw [show J = univ.image e from rfl, card_image_of_injective _ e.injective]
    simp
  rw [← hc]
  apply outside_bound
  intro f hf g hg outside
  funext i
  by_cases h : i ∈ J
  · obtain ⟨a, _, rfl⟩ := mem_image.mp h
    exact ((mem_filter.mp hf).2 a).trans ((mem_filter.mp hg).2 a).symm
  · exact outside i h

private theorem family_bound (D : Finset (Finset V)) (k : ℕ)
    (hD : ∀ S ∈ D, S.card = k) :
    (D.biUnion hitting).card ≤ D.card * (Nat.descFactorial 6 k * Fintype.card V ^ (6-k)) := by
  apply card_biUnion_le_card_mul
  intro S hS
  simpa only [hD S hS] using hitting_bound S

/-- All six endpoints are distinct, and no forbidden pair or quadruple occurs. -/
def admissible (B D : Finset (Finset V)) (f : Fin 6 → V) : Prop :=
  Function.Injective f ∧ (∀ S ∈ B, ¬ S ⊆ slotValues f) ∧ (∀ S ∈ D, ¬ S ⊆ slotValues f)

/-- The ordered triples surviving all exclusions. -/
def triples (E : Finset (V × V)) (B D : Finset (Finset V)) : Finset (Fin 3 → ↥E) :=
  univ.filter fun a => admissible B D (edgeSlots a)

/-- Lemma 6.3. The inequality is written additively to avoid truncated subtraction. -/
theorem selection_bound (E : Finset (V × V)) (B D : Finset (Finset V))
    (hB : ∀ S ∈ B, S.card = 2) (hD : ∀ S ∈ D, S.card = 4) :
    E.card ^ 3 ≤ (triples E B D).card + (15 * Fintype.card V ^ 5 +
      30 * B.card * Fintype.card V ^ 4 + 360 * D.card * Fintype.card V ^ 2) := by
  let bad := repetitions V ∪ B.biUnion hitting ∪ D.biUnion hitting
  have hb : bad.card ≤ 15 * Fintype.card V ^ 5 +
      30 * B.card * Fintype.card V ^ 4 + 360 * D.card * Fintype.card V ^ 2 := by
    have hp := family_bound B 2 hB
    have hq := family_bound D 4 hD
    rw [show Nat.descFactorial 6 2 = 30 by decide, show 6 - 2 = 4 by decide] at hp
    rw [show Nat.descFactorial 6 4 = 360 by decide, show 6 - 4 = 2 by decide] at hq
    exact (card_union_le _ _).trans ((Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add (repetitions_bound V) hp)) hq).trans
        (le_of_eq (by ring)))
  let rest := (univ : Finset (Fin 3 → ↥E)).filter fun a => ¬ admissible B D (edgeSlots a)
  have hr : rest.card ≤ bad.card := by
    refine card_le_card_of_injOn edgeSlots ?_ (edgeSlots_inj E).injOn
    intro a ha
    change edgeSlots a ∈ bad
    by_contra h
    apply (mem_filter.mp ha).2
    refine ⟨?_, ?_, ?_⟩
    · by_contra hn
      exact h (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hn⟩)))
    · intro S hS hs
      exact h (mem_union_left _ (mem_union_right _
        (mem_biUnion.mpr ⟨S, hS, mem_filter.mpr ⟨mem_univ _, hs⟩⟩)))
    · intro S hS hs
      exact h (mem_union_right _ (mem_biUnion.mpr ⟨S, hS, mem_filter.mpr ⟨mem_univ _, hs⟩⟩))
  have heq := card_filter_add_card_filter_not (s := (univ : Finset (Fin 3 → ↥E)))
    (fun a => admissible B D (edgeSlots a))
  rw [card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin] at heq
  rw [← heq]
  exact Nat.add_le_add le_rfl (hr.trans hb)

/-- The counting obstruction obtained by combining Lemmas 6.1 and 6.3.
No symmetry of the weights is required if the identities hold in every ordering. -/
theorem six_point_obstruction {F : Type*} [Field F] (h6 : (6 : F) ≠ 0)
    (E : Finset (V × V)) (B D : Finset (Finset V)) (W : V → V → F)
    (hB : ∀ S ∈ B, S.card = 2) (hD : ∀ S ∈ D, S.card = 4)
    (hne : ∀ e ∈ E, W e.1 e.2 ≠ 0)
    (hrel : ∀ a b c d : V, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      (∀ S ∈ B, ¬ S ⊆ ({a,b,c,d} : Finset V)) → ({a,b,c,d} : Finset V) ∉ D →
      W a b * W c d + W a c * W b d + W a d * W b c = 0) :
    E.card ^ 3 ≤ 15 * Fintype.card V ^ 5 + 30 * B.card * Fintype.card V ^ 4 +
      360 * D.card * Fintype.card V ^ 2 := by
  have he : triples E B D = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr ?_
    intro a ha
    let f := edgeSlots a
    obtain ⟨inj,hgB,hgD⟩ : admissible B D f := (mem_filter.mp ha).2
    have hh : FourAtom.Star (fun i j => W (f i) (f j)) := by
      intro j k l hj hk hl
      have sub : ({f 0, f j, f k, f l} : Finset V) ⊆ slotValues f := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> exact mem_values _ _
      have dist : ∀ {i j : Fin 6}, i < j → f i ≠ f j := fun h e => h.ne (inj e)
      exact hrel (f 0) (f j) (f k) (f l) (dist hj) (dist (hj.trans hk))
        (dist ((hj.trans hk).trans hl)) (dist hk) (dist (hk.trans hl)) (dist hl)
        (fun S hS hs => hgB S hS (Subset.trans hs sub)) (fun h => hgD _ h sub)
    exact FourAtom.noMatching h6 hh (hne _ (a 0).property)
      (hne _ (a 1).property) (hne _ (a 2).property)
  simpa only [he, card_empty, zero_add] using selection_bound E B D hB hD

#print axioms selection_bound
#print axioms six_point_obstruction

end
end DigitChanges
