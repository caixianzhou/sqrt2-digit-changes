import Std

/-!
Six vertices and four-point matching sums. Only the upper triangle is read.
Vertex labels 1,...,6 in the paper correspond to 0,...,5 in Fin 6.
Core Lean 4 only. No external packages or tactics are needed.
-/
namespace FourAtom
open Lean.Grind

abbrev Vertex := Fin 6
abbrev Weights (R : Type u) := Vertex → Vertex → R

section RingProof
variable {R : Type u} [CommRing R]

/-- The sum over the three pairings of four ordered, distinct vertices. -/
def H (w : Weights R) (i j k l : Vertex) : R :=
  w i j * w k l + w i k * w j l + w i l * w j k

/-- All 15 sorted quadruples. -/
def All (w : Weights R) : Prop :=
  ∀ i j k l : Vertex, i < j → j < k → k < l → H w i j k l = 0

/-- Just the ten sorted quadruples containing vertex 0. -/
def Star (w : Weights R) : Prop :=
  ∀ j k l : Vertex, 0 < j → j < k → k < l → H w 0 j k l = 0

theorem All.star {w : Weights R} (h : All w) : Star w :=
  fun j k l hj hk hl => h 0 j k l hj hk hl

def Z (xi yi xj yj : R) : R := xi * yj + xj * yi
def D (xi yi xj yj xk yk : R) : R :=
  2 * (xi * xj * yk + xi * xk * yj + xj * xk * yi)

/-- A combination of four equations, with no cancellation by a scalar. -/
private theorem triple {b xi yi xj yj xk yk u v t : R}
    (hij : b*u + xi*yj + xj*yi = 0)
    (hik : b*v + xi*yk + xk*yi = 0)
    (hjk : b*t + xj*yk + xk*yj = 0)
    (hijk : xi*t + xj*v + xk*u = 0) :
    D xi yi xj yj xk yk = 0 := by
  calc
    _ = xi*(b*t + xj*yk + xk*yj) + xj*(b*v + xi*yk + xk*yi)
        + xk*(b*u + xi*yj + xj*yi) - b*(xi*t + xj*v + xk*u) := by
          unfold D
          grind only
    _ = 0 := by rw [hij, hik, hjk, hijk]; grind only

/-- Polynomial identity used to remove all four D terms at once. -/
private theorem combine {x3 y3 x4 y4 x5 y5 x6 y6 : R}
    (a : D x3 y3 x4 y4 x5 y5 = 0) (b : D x3 y3 x4 y4 x6 y6 = 0)
    (c : D x3 y3 x5 y5 x6 y6 = 0) (d : D x4 y4 x5 y5 x6 y6 = 0) :
    6 * Z x3 y3 x4 y4 * Z x5 y5 x6 y6 ^ 2 = 0 := by
  calc
    _ = 3 * Z x5 y5 x6 y6 * (y6*D x3 y3 x4 y4 x5 y5 + y5*D x3 y3 x4 y4 x6 y6)
        - 2*y5*y6 * (2*(x4*D x3 y3 x5 y5 x6 y6 + x3*D x4 y4 x5 y5 x6 y6)
                      - (x6*D x3 y3 x4 y4 x5 y5 + x5*D x3 y3 x4 y4 x6 y6)) := by
          unfold D Z
          grind only
    _ = 0 := by rw [a,b,c,d]; grind only

private theorem solvePair {b u x y z t : R} (h : b*u + x*t + z*y = 0) :
    Z x y z t = -(b*u) := by
  unfold Z
  grind only

private theorem finish {b u v : R}
    (h : 6 * (-(b*u)) * (-(b*v)) ^ 2 = 0) : 6 * b ^ 3 * u * v ^ 2 = 0 := by
  grind only

/-- Division-free identity. It holds even in rings with zero divisors. -/
theorem certificate {w : Weights R} (s : Star w) :
    6 * w 0 1 ^ 3 * w 2 3 * w 4 5 ^ 2 = 0 := by
  have h34 := s 1 2 3 (by decide) (by decide) (by decide)
  have h35 := s 1 2 4 (by decide) (by decide) (by decide)
  have h36 := s 1 2 5 (by decide) (by decide) (by decide)
  have h45 := s 1 3 4 (by decide) (by decide) (by decide)
  have h46 := s 1 3 5 (by decide) (by decide) (by decide)
  have h56 := s 1 4 5 (by decide) (by decide) (by decide)
  have h345 := s 2 3 4 (by decide) (by decide) (by decide)
  have h346 := s 2 3 5 (by decide) (by decide) (by decide)
  have h356 := s 2 4 5 (by decide) (by decide) (by decide)
  have h456 := s 3 4 5 (by decide) (by decide) (by decide)
  unfold H at h34 h35 h36 h45 h46 h56 h345 h346 h356 h456
  have key := combine (triple h34 h35 h45 h345) (triple h34 h36 h46 h346)
    (triple h35 h36 h56 h356) (triple h45 h46 h56 h456)
  rw [solvePair h34, solvePair h56] at key
  exact finish key

/-- Integral-domain version. The zero-product law is stated explicitly. -/
theorem noMatchingDomain (zeroProduct : ∀ x y : R, x*y = 0 → x = 0 ∨ y = 0)
    {w : Weights R} (h6 : (6 : R) ≠ 0) (s : Star w)
    (ha : w 0 1 ≠ 0) (hb : w 2 3 ≠ 0) (hc : w 4 5 ≠ 0) : False := by
  have nz : ∀ ⦃x y : R⦄, x ≠ 0 → y ≠ 0 → x*y ≠ 0 :=
    fun x y hx hy h => (zeroProduct x y h).elim hx hy
  have ha3 : w 0 1 ^ 3 ≠ 0 := by
    rw [Semiring.pow_succ, Semiring.pow_succ, Semiring.pow_succ,
        Semiring.pow_zero, Semiring.one_mul]
    exact nz (nz ha ha) ha
  have hc2 : w 4 5 ^ 2 ≠ 0 := by
    rw [Semiring.pow_succ, Semiring.pow_succ, Semiring.pow_zero, Semiring.one_mul]
    exact nz hc hc
  exact nz (nz (nz h6 ha3) hb) hc2 (certificate s)

end RingProof

section FieldProof
variable {F : Type u} [Field F]

private theorem nz {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : x*y ≠ 0 :=
  fun h => (Field.of_mul_eq_zero h).elim hx hy

/-- Three disjoint nonzero edges contradict the ten star equations. -/
theorem noMatching {w : Weights F} (h6 : (6 : F) ≠ 0) (s : Star w)
    (ha : w 0 1 ≠ 0) (hb : w 2 3 ≠ 0) (hc : w 4 5 ≠ 0) : False :=
  noMatchingDomain (fun _ _ => Field.of_mul_eq_zero) h6 s ha hb hc

/-- Characteristic at least five, all 15 equations. -/
theorem noMatchingOfChar {p : Nat} [IsCharP F p] (hp : 5 ≤ p)
    {w : Weights F} (h : All w)
    (ha : w 0 1 ≠ 0) (hb : w 2 3 ≠ 0) (hc : w 4 5 ≠ 0) : False := by
  have h2 : (2 : F) ≠ 0 := fun e =>
    (by decide : (2 : Nat) ≠ 0) ((IsCharP.ofNat_eq_zero_iff_of_lt p (by omega : 2 < p)).mp e)
  have h3 : (3 : F) ≠ 0 := fun e =>
    (by decide : (3 : Nat) ≠ 0) ((IsCharP.ofNat_eq_zero_iff_of_lt p (by omega : 3 < p)).mp e)
  have h6 : (6 : F) ≠ 0 := by
    rw [show (6 : F) = 2*3 by grind only]
    exact nz h2 h3
  exact noMatching h6 h.star ha hb hc

/-- Apply the theorem to six labelled vertices of any weighted graph.
    Symmetry of W is not needed if the relation holds for every ordering. -/
theorem onVertices {V : Type v} {p : Nat} [IsCharP F p] (hp : 5 ≤ p)
    (W : V → V → F) (f : Vertex → V)
    (inj : ∀ ⦃i j⦄, f i = f j → i = j)
    (h : ∀ a b c d : V, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      W a b * W c d + W a c * W b d + W a d * W b c = 0)
    (ha : W (f 0) (f 1) ≠ 0) (hb : W (f 2) (f 3) ≠ 0)
    (hc : W (f 4) (f 5) ≠ 0) : False := by
  have distinct : ∀ ⦃i j : Vertex⦄, i < j → f i ≠ f j := by
    intro i j hij heq
    exact Fin.ne_of_lt hij (inj heq)
  apply noMatchingOfChar hp (w := fun i j => W (f i) (f j)) _ ha hb hc
  intro i j k l hij hjk hkl
  have hik := Fin.lt_trans hij hjk
  exact h (f i) (f j) (f k) (f l) (distinct hij) (distinct hik)
    (distinct (Fin.lt_trans hik hkl)) (distinct hjk)
    (distinct (Fin.lt_trans hjk hkl)) (distinct hkl)

end FieldProof

#print axioms certificate
#print axioms noMatchingDomain
#print axioms noMatching
#print axioms noMatchingOfChar
#print axioms onVertices
end FourAtom
