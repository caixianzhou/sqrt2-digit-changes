import Mathlib.Tactic.Ring

/-!
Eight-vertex certificate for the four-point matching sums.
Only increasing pairs are used. The paper's vertices 1 through 8
correspond to the elements 0 through 7 of `Fin 8`.
-/

namespace DigitChanges.Eight

abbrev Vertex := Fin 8
abbrev Weights (R : Type u) := Vertex → Vertex → R

variable {R : Type u} [CommRing R]

/-- Sum over the three pairings of four ordered vertices. -/
def H (w : Weights R) (i j k l : Vertex) : R :=
  w i j * w k l + w i k * w j l + w i l * w j k

/-- Only the equations containing the first vertex are required. -/
def Star (w : Weights R) : Prop :=
  ∀ i j k : Vertex, 0 < i → i < j → j < k → H w 0 i j k = 0

private def Z (w : Weights R) (i j : Vertex) : R :=
  w 0 i * w 1 j + w 0 j * w 1 i

private def D (w : Weights R) (i j k : Vertex) : R :=
  2 * (w 0 i * w 0 j * w 1 k + w 0 i * w 0 k * w 1 j + w 0 j * w 0 k * w 1 i)

private theorem pair {w : Weights R} (h : Star w) (i j : Vertex)
    (hi : 1 < i) (hij : i < j) : w 0 1 * w i j = - Z w i j := by
  have h0 := h 1 i j (by decide) hi hij
  unfold H at h0
  calc
    _ = (w 0 1 * w i j + w 0 i * w 1 j + w 0 j * w 1 i) - Z w i j := by
      unfold Z
      ring
    _ = _ := by rw [h0, zero_sub]

private theorem triple {w : Weights R} (h : Star w) (i j k : Vertex)
    (hi : 1 < i) (hij : i < j) (hjk : j < k) : D w i j k = 0 := by
  calc
    _ = w 0 i * H w 0 1 j k + w 0 j * H w 0 1 i k +
        w 0 k * H w 0 1 i j - w 0 1 * H w 0 i j k := by
      unfold D H
      ring
    _ = 0 := by
      rw [h 1 j k (by decide) (Fin.lt_trans hi hij) hjk,
          h 1 i k (by decide) hi (Fin.lt_trans hij hjk),
          h 1 i j (by decide) hi hij, h i j k (Fin.lt_trans (by decide : (0 : Vertex) < 1) hi) hij hjk]
      ring

/-- Group the two choices from the last edge into one polynomial identity. -/
private theorem four {w : Weights R} (h : Star w) (i j k l : Vertex)
    (hi : 1 < i) (hij : i < j) (hjk : j < k) (hkl : k < l) :
    6 * w 0 i * w 0 j * Z w k l = 0 := by
  calc
    _ = 2 * (w 0 j * D w i k l + w 0 i * D w j k l) -
        (w 0 l * D w i j k + w 0 k * D w i j l) := by
      unfold Z D
      ring
    _ = 0 := by
      rw [triple h i k l hi (Fin.lt_trans hij hjk) hkl,
          triple h j k l (Fin.lt_trans hi hij) hjk hkl,
          triple h i j k hi hij hjk, triple h i j l hi hij (Fin.lt_trans hjk hkl)]
      ring

/-- The eight-vertex identity holds in every commutative ring, including rings
with zero divisors. No weight or scalar is cancelled. -/
theorem certificate {w : Weights R} (h : Star w) :
    6 * w 0 1 ^ 3 * w 2 3 * w 4 5 * w 6 7 = 0 := by
  calc
    _ = 6 * (w 0 1 * w 2 3) * (w 0 1 * w 4 5) * (w 0 1 * w 6 7) := by ring
    _ = -(6 * w 0 2 * w 0 4 * Z w 6 7) * w 1 3 * w 1 5
        - (6 * w 0 2 * w 0 5 * Z w 6 7) * w 1 3 * w 1 4
        - (6 * w 0 3 * w 0 4 * Z w 6 7) * w 1 2 * w 1 5
        - (6 * w 0 3 * w 0 5 * Z w 6 7) * w 1 2 * w 1 4 := by
      rw [pair h 2 3 (by decide) (by decide), pair h 4 5 (by decide) (by decide),
          pair h 6 7 (by decide) (by decide)]
      unfold Z
      ring
    _ = 0 := by
      rw [four h 2 4 6 7 (by decide) (by decide) (by decide) (by decide),
          four h 2 5 6 7 (by decide) (by decide) (by decide) (by decide),
          four h 3 4 6 7 (by decide) (by decide) (by decide) (by decide),
          four h 3 5 6 7 (by decide) (by decide) (by decide) (by decide)]
      ring

#print axioms certificate

end DigitChanges.Eight
