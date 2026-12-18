import DigitChanges.PrimeGeneral
import DigitChanges.Twisted
import DigitChanges.Quadratic
import DigitChanges.Decimal

namespace DigitChanges

theorem nonsquare_primes {b a : ℕ} (hb : 0 < b) (ha : 0 < a) (hn : ¬ IsSquare a) :
    PrimeSupply b (a:ℤ) := by
  let : NeZero (4*a) := ⟨by omega⟩
  exact primeSupply_of_twist hb ha
    (twisted_mertens (Jacobi.χ a) (Jacobi.nontrivial ha hn))

/-- Uniform signed digit theorem in arbitrary base, for all nonsquare
integer radicands. Positive multiples may be absorbed into the radicand. -/
theorem all_signed : AllSigned := by
  intro b hb a ha hn
  apply signed_of_local_and_primes hb _ LocalCount.jump_bound
    (nonsquare_primes (by omega) ha hn)
  rw [Real.sq_sqrt (by positivity), Int.cast_natCast]

theorem quadratic_changes {b : ℕ} [NeZero b] (hb : 1 < b)
    {ξ : ℝ} (hξ : (minpoly ℚ ξ).natDegree = 2) (P : ℕ) (hp : 0 < P) :
    ShiftBound (Real.digits (Int.fract ξ) b) P :=
  quadratic_degree_two_of_all_signed all_signed hb hξ P hp

#print axioms nonsquare_primes
#print axioms all_signed
#print axioms quadratic_changes
end DigitChanges
