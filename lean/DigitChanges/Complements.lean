import Mathlib.Tactic
namespace DigitChanges.LocalCount
open Finset
variable {V : Type*} [DecidableEq V]

def complementary (a b c d : V) : Fin 3 → Bool → Finset V
  | 0,false => {a,b}
  | 0,true => {c,d}
  | 1,false => {a,c}
  | 1,true => {b,d}
  | 2,false => {a,d}
  | 2,true => {b,c}

variable {a b c d : V} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
include hab hac had hbc hbd hcd

theorem complementary_inj (i j : Fin 3) (f g : Bool) :
    complementary a b c d i f = complementary a b c d j g → i = j ∧ f = g := by
  fin_cases i <;> fin_cases j <;> cases f <;> cases g <;>
    simp [complementary] <;> intro h <;>
    have ha := Finset.ext_iff.mp h a <;> have hb := Finset.ext_iff.mp h b <;>
    have hc := Finset.ext_iff.mp h c <;> grind

theorem complementary_card (i : Fin 3) (f : Bool) :
    (complementary a b c d i f).card = 2 := by
  fin_cases i <;> cases f <;> simp [complementary,hab,hac,had,hbc,hbd,hcd]

theorem complementary_partition (i : Fin 3) (f : Bool) :
    complementary a b c d i f ∪ complementary a b c d i (!f) = {a,b,c,d} ∧
    Disjoint (complementary a b c d i f) (complementary a b c d i (!f)) := by
  fin_cases i <;> cases f <;> simp [complementary,disjoint_left,Finset.ext_iff] <;> grind

theorem complementary_complete (X Y : Finset V) (hU : X ∪ Y = {a,b,c,d})
    (hD : Disjoint X Y) (hX : X.card=2) (_hY : Y.card=2) :
    ∃ i f, X = complementary a b c d i f ∧ Y = complementary a b c d i (!f) := by
  have h : ∃ i f, X = complementary a b c d i f := by
    obtain ⟨x,y,hxy,hX'⟩ := card_eq_two.mp hX
    have hx : x ∈ ({a,b,c,d} : Finset V) := by rw [← hU, hX']; simp
    have hy : y ∈ ({a,b,c,d} : Finset V) := by rw [← hU, hX']; simp
    rw [hX']
    simp only [mem_insert, mem_singleton] at hx hy
    refine (show {x,y} = ({a,b} : Finset V) ∨ {x,y} = ({a,c} : Finset V) ∨
      {x,y} = ({a,d} : Finset V) ∨ {x,y} = ({b,c} : Finset V) ∨
      {x,y} = ({b,d} : Finset V) ∨ {x,y} = ({c,d} : Finset V) from ?_).elim
      (fun h => ⟨0,false,h⟩) ?_
    · grind [Finset.pair_comm]
    · rintro (h|h|h|h|h)
      · exact ⟨1,false,h⟩
      · exact ⟨2,false,h⟩
      · exact ⟨2,true,h⟩
      · exact ⟨1,true,h⟩
      · exact ⟨0,true,h⟩
  obtain ⟨i,f,rfl⟩ := h
  obtain ⟨hu,hd⟩ := complementary_partition hab hac had hbc hbd hcd i f
  refine ⟨i,f,rfl,?_⟩
  rw [disjoint_left] at hD hd
  ext x
  have hu' := Finset.ext_iff.mp (hU.trans hu.symm) x
  rw [mem_union,mem_union] at hu'
  specialize hD (a:=x)
  specialize hd (a:=x)
  tauto
end DigitChanges.LocalCount
