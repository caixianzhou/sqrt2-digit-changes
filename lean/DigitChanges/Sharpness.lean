import Mathlib
import FourAtom

/-!
# Sharpness of the six-vertex certificate (Proposition 6.4)

The upper triangle gives the edge weights. Labels 0,...,5 correspond to
1,...,6 in the paper. The equivalence uses rings in Type, which include the test ring.
The sufficient direction follows from FourAtom.certificate, a theorem
valid in every universe.
-/
namespace DigitChanges.Sharpness
open FourAtom

/-- A single test ring combines the two bad characteristics. -/
def parityWeight : Weights (ZMod 6) := fun i j =>
  if i.val % 2 = j.val % 2 then 4 else 1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem mod_six : All parityWeight ∧
    parityWeight 0 1 = 1 ∧ parityWeight 2 3 = 1 ∧ parityWeight 4 5 = 1 := by
  unfold All
  decide +kernel

/-- The ideal of universal integer multipliers of the fixed monomial is (6). -/
theorem scalar_iff (c : ℤ) :
    (∀ (R : Type) [CommRing R] (w : Weights R), Star w →
       (c : R) * w 0 1 ^ 3 * w 2 3 * w 4 5 ^ 2 = 0) ↔ 6 ∣ c := by
  constructor
  · intro h
    obtain ⟨hh, ha, hb, hc⟩ := mod_six
    have hz := h (ZMod 6) parityWeight hh.star
    rw [ha,hb,hc,one_pow,one_pow,mul_one,mul_one,mul_one] at hz
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd c 6).mp hz
  · rintro ⟨d, rfl⟩ R inst w h
    push_cast
    calc
      _ = (d : R) * (6 * w 0 1 ^ 3 * w 2 3 * w 4 5 ^ 2) := by ring
      _ = 0 := by rw [FourAtom.certificate h, mul_zero]

/-- If one triple is omitted, give its vertices one colour, and the
remaining two vertices the other. All edges at the anchor have weight 1. -/
def coloured (i j k : Vertex) : Weights ℤ := fun a b =>
  let colour (u : Vertex) := u == i || u == j || u == k
  if a = 0 then 1 else if colour a = colour b then 2 else -1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem omit_one :
    ∀ i j k : Vertex, 0 < i → i < j → j < k →
    (∀ a b : Vertex, a < b → coloured i j k a b ≠ 0) ∧
    (∀ a b c : Vertex, 0 < a → a < b → b < c →
        H (coloured i j k) 0 a b c =
          if (a,b,c) = (i,j,k) then 6 else 0) := by
  decide +kernel

/-- All fifteen equations can hold with two disjoint nonzero edges. -/
def twoWeight : Weights ℤ := fun i j =>
  if (i = 0 ∧ (j = 1 ∨ j = 2)) ∨ (i = 2 ∧ j = 3) then 1
  else if i = 1 ∧ j = 3 then -1 else 0

set_option maxRecDepth 4096 in
theorem two_edges : All twoWeight ∧ twoWeight 0 1 ≠ 0 ∧ twoWeight 2 3 ≠ 0 := by
  unfold All
  decide +kernel

#print axioms scalar_iff
#print axioms mod_six
#print axioms omit_one
#print axioms two_edges

end DigitChanges.Sharpness

