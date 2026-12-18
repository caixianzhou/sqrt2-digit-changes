import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic

/-! A nonprincipal quadratic character for any positive nonsquare radicand.
No squarefree hypothesis is needed. -/

noncomputable section
namespace DigitChanges.Jacobi

def value (a n : ℕ) : ℂ :=
  if Odd n then (jacobiSym (a : ℤ) n : ℂ) else 0

theorem value_mul (a m n : ℕ) : value a (m*n) = value a m * value a n := by
  unfold value
  by_cases hm : Odd m
  · by_cases hn : Odd n
    · have hm0 : m ≠ 0 := by rintro rfl; simp at hm
      have hn0 : n ≠ 0 := by rintro rfl; simp at hn
      simp [hm,hn,jacobiSym.mul_right' _ hm0 hn0]
    · simp [Nat.odd_mul,hn]
  · simp [Nat.odd_mul,hm]

theorem value_mod (a n : ℕ) : value a (n % (4*a)) = value a n := by
  have hmod : Odd (n % (4*a)) ↔ Odd n := by
    rw [Nat.odd_iff,Nat.odd_iff,Nat.mod_mod_of_dvd n (by use 2*a; ring : 2 ∣ 4*a)]
  unfold value
  by_cases hn : Odd n
  · simp only [hmod, hn, ↓reduceIte]
    rw [← jacobiSym.mod_right' a hn]
  · simp [hmod,hn]

theorem unit_of_ne_zero {a n : ℕ} (h : value a n ≠ 0) : IsUnit (n : ZMod (4*a)) := by
  have hn : Odd n := by by_contra h'; simp [value,h'] at h
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have ha : (a : ℤ).gcd n = 1 := by
    by_contra hh
    have he := jacobiSym.eq_zero_iff.mpr ⟨hn0,hh⟩
    simp [value,hn,he] at h
  rw [Int.gcd_natCast_natCast] at ha
  have hh : Nat.Coprime a n := ha
  exact (ZMod.isUnit_iff_coprime n _).mpr
    (((Nat.coprime_two_right.mpr hn).pow_right 2).mul_right hh.symm)

/-- For positive a, the Jacobi symbol on odd arguments, extended by zero on even arguments.
At level zero use the principal character. -/
def χ (a : ℕ) : DirichletCharacter ℂ (4*a) :=
  if h : 0 < a then
    { toFun := fun x => value a x.val
      map_one' := by
        let : Fact (1 < 4*a) := ⟨by omega⟩
        rw [ZMod.val_one]
        simp [value]
      map_mul' := by
        intro x y
        rw [ZMod.val_mul,value_mod,value_mul]
      map_nonunit' := by
        intro x hx
        let : NeZero (4*a) := ⟨by omega⟩
        by_contra hh
        have he := unit_of_ne_zero hh
        rw [ZMod.natCast_zmod_val] at he
        exact hx he }
  else 1

theorem nat_apply {a : ℕ} (ha : 0 < a) (n : ℕ) : χ a n = value a n := by
  rw [χ,dite_eq_left ha]
  change value a (n : ZMod (4*a)).val = _
  rw [ZMod.val_natCast,value_mod]

theorem odd_apply {a n : ℕ} (ha : 0 < a) (hn : Odd n) :
    χ a n = (jacobiSym (a : ℤ) n : ℂ) := by simp [nat_apply ha,value,hn]

theorem even_apply {a n : ℕ} (ha : 0 < a) (hn : Even n) : χ a n = 0 := by
  simp [nat_apply ha,value,Nat.not_odd_iff_even.mpr hn]

theorem trichotomy (a n : ℕ) : χ a n = 0 ∨ χ a n = 1 ∨ χ a n = -1 := by
  by_cases ha : 0 < a
  · by_cases hn : Odd n
    · rw [odd_apply ha hn]
      rcases jacobiSym.trichotomy (a : ℤ) n with he|he|he <;> simp [he]
    · exact Or.inl (even_apply ha (Nat.not_odd_iff_even.mp hn))
  · rw [χ,dite_eq_right ha]
    by_cases hu : IsUnit (n : ZMod (4*a))
    · exact Or.inr (Or.inl (MulChar.one_apply hu))
    · exact Or.inl (MulChar.map_nonunit _ hu)

theorem at_prime {a p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (ha : a < p) (ha0 : 0 < a) :
    χ a p = 1 ∨ χ a p = -1 := by
  have hu := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ha0 ha)).symm
  have he : (a : ℤ).gcd p = 1 := by rw [Int.gcd_natCast_natCast]; exact hu
  rw [odd_apply ha0 (hp.odd_of_ne_two (by omega))]
  rcases jacobiSym.eq_one_or_neg_one he with he|he <;> simp [he]

theorem power {a p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (h : χ a p = -1) :
    ((a:ℤ) : ZMod p)^((p-1)/2) = -1 := by
  let : Fact p.Prime := ⟨hp⟩
  have ho := hp.odd_of_ne_two (by omega)
  have he : (p-1)/2 = p/2 := by rw [Nat.odd_iff] at ho; omega
  have ha : 0 < a := by
    by_contra hn
    rw [χ,dite_eq_right hn] at h
    by_cases hu : IsUnit (p : ZMod (4*a))
    · rw [MulChar.one_apply hu] at h; norm_num at h
    · rw [MulChar.map_nonunit _ hu] at h; norm_num at h
  rw [odd_apply ha ho] at h
  have hh : jacobiSym (a:ℤ) p = -1 := by exact_mod_cast h
  rw [he, ← legendreSym.eq_pow, jacobiSym.legendreSym.to_jacobiSym,hh]
  norm_num

/-- Prescribe a quadratic nonresidue modulo an odd prime factor and +1 on the
complement. For the prime 2 use the supplementary law at 5 modulo 8. -/
theorem witness_factor {p b : ℕ} (hp : p.Prime) (hcop : Nat.Coprime p b) :
    ∃ n : ℕ, Odd n ∧ jacobiSym (p : ℤ) n = -1 ∧ jacobiSym (b : ℤ) n = 1 := by
  have hrest (n : ℕ) (hn : Odd n) (hmod : n ≡ 1 [MOD 4*b]) : jacobiSym (b : ℤ) n = 1 := by
    rw [jacobiSym.mod_right' b hn,show n % (4*b) = 1 % (4*b) from hmod,
      ← jacobiSym.mod_right' b (show Odd 1 by decide),jacobiSym.one_right]
  by_cases hp2 : p = 2
  · subst p
    obtain ⟨n,hn,hb⟩ := Nat.chineseRemainder (hcop.pow_left 3) 5 1
    have h8 : n % 8 = 5 := hn
    have hodd : Odd n := Nat.odd_iff.mpr (by omega)
    have h4 : n ≡ 1 [MOD 4] := by change n % 4 = 1; omega
    refine ⟨n,hodd,?_,hrest n hodd ((Nat.modEq_and_modEq_iff_modEq_mul (hcop.pow_left 2)).mp
      ⟨h4,hb⟩)⟩
    rw [Nat.cast_ofNat, jacobiSym.at_two hodd,ZMod.χ₈_nat_eq_if_mod_eight]
    simp [Nat.odd_iff.mp hodd,h8]
  · let : Fact p.Prime := ⟨hp⟩
    have hodd := hp.odd_of_ne_two hp2
    have hc : Nat.Coprime p (4*b) :=
      ((Nat.coprime_two_right.mpr hodd).pow_right 2).mul_right hcop
    obtain ⟨t,ht⟩ := quadraticChar_exists_neg_one
      (show ringChar (ZMod p) ≠ 2 by rw [ZMod.ringChar_zmod_n]; exact hp2)
    obtain ⟨n,hn,hb⟩ := Nat.chineseRemainder hc t.val 1
    have h4 : n % 4 = 1 := hb.of_dvd (dvd_mul_right 4 b)
    have hno : Odd n := Nat.odd_iff.mpr (by omega)
    refine ⟨n,hno,?_,hrest n hno hb⟩
    rw [jacobiSym.quadratic_reciprocity_one_mod_four' hodd h4,
      ZMod.nonsquare_iff_jacobiSym_eq_neg_one,Int.cast_natCast,
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr hn,ZMod.natCast_zmod_val]
    exact quadraticChar_neg_one_iff_not_isSquare.mp ht

theorem witness {a : ℕ} (ha : 0 < a) (hn : ¬ IsSquare a) :
    ∃ n : ℕ, Odd n ∧ jacobiSym (a : ℤ) n = -1 := by
  rw [Nat.isSquare_iff_even_factorization] at hn
  push Not at hn
  obtain ⟨p,hp,he⟩ := hn
  have he' := Nat.not_even_iff_odd.mp he
  have hc := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp ha.ne')
  obtain ⟨n,hno,hnp,hnb⟩ := witness_factor hp hc
  refine ⟨n,hno,?_⟩
  conv_lhs => arg 1; rw [← Nat.ordProj_mul_ordCompl_eq_self a p]
  rw [Nat.cast_mul,Nat.cast_pow,jacobiSym.mul_left,jacobiSym.pow_left,hnp,hnb,
    he'.neg_one_pow,mul_one]

theorem nontrivial {a : ℕ} (ha : 0 < a) (hn : ¬ IsSquare a) : χ a ≠ 1 := by
  obtain ⟨n,hodd,hneg⟩ := witness ha hn
  have hh : χ a n = -1 := by rw [odd_apply ha hodd,hneg]; norm_num
  intro h
  rw [h] at hh
  by_cases hu : IsUnit (n : ZMod (4*a))
  · rw [MulChar.one_apply hu] at hh; norm_num at hh
  · rw [MulChar.map_nonunit _ hu] at hh; norm_num at hh

#print axioms nontrivial
#print axioms power
end DigitChanges.Jacobi
