import DigitChanges.PrimeTwo
import DigitChanges.PrecisionInput

namespace DigitChanges

/-- Theorem 1.1. The implicit constant and threshold are uniform over all
bounded signed expansions of the given integral multiple of √2. -/
theorem signed_decimal (u : ℕ) (hu : 0 < u) :
    SignedBound 10 ((u:ℝ) * Real.sqrt 2) :=
  signed_two_of_local LocalCount.jump_bound (by decide) hu

/-- Corollary 1.2, on ordinary digits of the fractional part of √2. -/
theorem decimal_changes (P : ℕ) (hp : 0 < P) :
    ShiftBound (Real.digits (Int.fract (Real.sqrt 2)) 10) P :=
  decimal_of_signed signed_decimal P hp

#print axioms signed_decimal
#print axioms decimal_changes
end DigitChanges
