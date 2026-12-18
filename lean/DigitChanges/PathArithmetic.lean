import DigitChanges.PathPrune

/-!
Cross-multiplication, integer separation and the prime divisor argument for
paths of length at most four. We keep all products unreduced.
-/
namespace DigitChanges

open Finset

/-- Data supplied by a path of length k from x to y that avoids primes in D.
Neither the intermediate points nor the actual choice of rows are needed
for the endpoint argument. -/
structure PathRatio (c : ℝ) (U k : ℕ) (D : Finset ℕ) (x y : ℕ) where
  num : ℕ
  den : ℕ
  num_le : num ≤ U ^ k
  den_le : den ≤ U ^ k
  avoid : ∀ p ∈ D, p.Prime → ¬p ∣ num ∧ ¬p ∣ den
  fwd : (x : ℝ) * num ≤ (y : ℝ) * den * c ^ k
  bwd : (y : ℝ) * den ≤ (x : ℝ) * num * c ^ k

namespace PathRatio

variable {P E D : Finset ℕ} {B J U k x y p : ℕ} {c : ℝ}

def nil (c : ℝ) (U : ℕ) (D : Finset ℕ) (x : ℕ) : PathRatio c U 0 D x x where
  num := 1
  den := 1
  num_le := by simp
  den_le := by simp
  avoid := fun _ _ hp => ⟨hp.not_dvd_one,hp.not_dvd_one⟩
  fwd := by simp
  bwd := by simp

private theorem compose {x z y a b m n : ℕ} (hc : 1 ≤ c)
    (h1 : (x : ℝ) * a ≤ (z : ℝ) * b * c)
    (h2 : (z : ℝ) * m ≤ (y : ℝ) * n * c ^ k) :
    (x : ℝ) * ↑(a * m) ≤ (y : ℝ) * ↑(b * n) * c ^ (k+1) := by
  push_cast
  calc
    _ = (x : ℝ) * a * m := by ring
    _ ≤ (z : ℝ) * b * c * m := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
    _ = (z : ℝ) * m * (b * c) := by ring
    _ ≤ (y : ℝ) * n * c ^ k * (b * c) :=
      mul_le_mul_of_nonneg_right h2 (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hc))
    _ = _ := by ring

private theorem avoid_power {q n e : ℕ} (hq : q.Prime) (hp : p.Prime)
    (h : q ≠ p) (hn : ¬ q ∣ n) : ¬ q ∣ p ^ e * n := by
  intro he
  rcases hq.dvd_mul.mp he with hq'|hq'
  · exact h ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hq'))
  · exact hn hq'

/-- Prepend a move within one row. Multiplying by the original powers,
without subtracting indices, covers both signs of the exponent. -/
def step (S : ApproxFamily P E B J U c) (hp : p ∈ P) (hd : p ∉ D)
    (b : Fin B) (i j : Fin (J+1))
    (W : PathRatio c U k (insert p D) (S.n p b j) y) :
    PathRatio c U (k+1) D (S.n p b i) y where
  num := p ^ j.val * W.num
  den := p ^ i.val * W.den
  num_le := by
    rw [pow_succ' U]
    exact Nat.mul_le_mul ((Nat.pow_le_pow_right (S.hp p hp).pos
      (Nat.le_of_lt_succ j.isLt)).trans (S.bound p hp)) W.num_le
  den_le := by
    rw [pow_succ' U]
    exact Nat.mul_le_mul ((Nat.pow_le_pow_right (S.hp p hp).pos
      (Nat.le_of_lt_succ i.isLt)).trans (S.bound p hp)) W.den_le
  avoid := by
    intro q hq hq'
    have hqp : q ≠ p := by rintro rfl; contradiction
    have hW := W.avoid q (mem_insert_of_mem hq) hq'
    exact ⟨avoid_power hq' (S.hp p hp) hqp hW.1, avoid_power hq' (S.hp p hp) hqp hW.2⟩
  fwd := compose S.cpos (by push_cast; exact S.mul p hp b i j) W.fwd
  bwd := by
    have h1 : (y : ℝ) * W.den ≤ (S.n p b j : ℝ) * W.num * c ^ k := W.bwd
    have h2 := S.mul p hp b j i
    have hc : 0 ≤ c := le_trans zero_le_one S.cpos
    push_cast
    calc
      _ = (y : ℝ) * W.den * (p : ℝ) ^ i.val := by ring
      _ ≤ (S.n p b j : ℝ) * W.num * c ^ k * (p : ℝ) ^ i.val :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (S.n p b j : ℝ) * (p : ℝ) ^ i.val * (W.num * c ^ k) := by ring
      _ ≤ (S.n p b i : ℝ) * (p : ℝ) ^ j.val * c * (W.num * c ^ k) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = _ := by ring

/-- At length k ≤ 4 each unreduced cross-product is bounded by U^8.
The two-sided distortion bound makes the gap strictly less than 1. -/
theorem cross_le (W V : PathRatio c U k D x y) (hx : 0 < x) (hc : 1 ≤ c)
    (hU : 0 < U) (hk : k ≤ 4) (hsep : (U : ℝ)^8 * (c^8 - 1) < 1) :
    W.num * V.den ≤ V.num * W.den := by
  have hx' : 0 < (x : ℝ) := by exact_mod_cast hx
  have hc' : 0 ≤ c := zero_le_one.trans hc
  have hh : (↑(W.num * V.den) : ℝ) ≤ ↑(V.num * W.den) * c ^ (k+k) := by
    apply le_of_mul_le_mul_left _ hx'
    push_cast
    calc
      _ = (x : ℝ) * W.num * V.den := by ring
      _ ≤ (y : ℝ) * W.den * c ^ k * V.den :=
        mul_le_mul_of_nonneg_right W.fwd (Nat.cast_nonneg _)
      _ = (y : ℝ) * V.den * (W.den * c ^ k) := by ring
      _ ≤ (x : ℝ) * V.num * c ^ k * (W.den * c ^ k) :=
        mul_le_mul_of_nonneg_right V.bwd (by positivity)
      _ = _ := by ring
  have h1 := hh.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hc (show k+k ≤ 8 by omega)) (Nat.cast_nonneg _))
  have h2 : (↑(V.num * W.den) : ℝ) ≤ (U : ℝ)^8 := by
    have h := Nat.mul_le_mul V.num_le W.den_le
    rw [← pow_add] at h
    exact_mod_cast h.trans (Nat.pow_le_pow_right hU (show k+k ≤ 8 by omega))
  have h3 := (mul_le_mul_of_nonneg_right h2
    (sub_nonneg.mpr (one_le_pow₀ (n:=8) hc))).trans_lt hsep
  have h4 : (↑(W.num * V.den) : ℝ) < ↑(V.num * W.den) + 1 := by linarith only [h1,h3]
  have h5 : W.num * V.den < V.num * W.den + 1 := by exact_mod_cast h4
  omega

theorem cross_eq (W V : PathRatio c U k D x y) (hx : 0 < x) (hc : 1 ≤ c)
    (hU : 0 < U) (hk : k ≤ 4) (hsep : (U : ℝ)^8 * (c^8 - 1) < 1) :
    W.num * V.den = V.num * W.den :=
  le_antisymm (W.cross_le V hx hc hU hk hsep) (V.cross_le W hx hc hU hk hsep)

private theorem exponent_le {a b m n : ℕ} (hp : 0 < p)
    (hm : ¬ p ∣ m) (he : p ^ a * m = p ^ b * n) : b ≤ a := by
  by_contra! hl
  have h : p ^ a * p ∣ p ^ a * m := by
    rw [← pow_succ,he]
    exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow _ hl) _
  exact hm (Nat.dvd_of_mul_dvd_mul_left (pow_pos hp a) h)

/-- Once the first row has been fixed, two branches ending at the same
point must use the same next column. Each tail avoids the row's prime. -/
theorem branch_unique (S : ApproxFamily P E B J U c) (hp : p ∈ P) (hd : p ∉ D)
    (b : Fin B) (i j j' : Fin (J+1))
    (W : PathRatio c U k (insert p D) (S.n p b j) y)
    (V : PathRatio c U k (insert p D) (S.n p b j') y)
    (hk : k+1 ≤ 4) (hsep : (U : ℝ)^8 * (c^8 - 1) < 1) : j = j' := by
  have hprime := S.hp p hp
  have hu := (pow_pos hprime.pos J).trans_le (S.bound p hp)
  have he := (step S hp hd b i j W).cross_eq (step S hp hd b i j' V)
    (S.npos p hp b i) S.cpos hu hk hsep
  change p ^ j.val * W.num * (p ^ i.val * V.den) =
    p ^ j'.val * V.num * (p ^ i.val * W.den) at he
  have he' : p ^ j.val * (W.num * V.den) = p ^ j'.val * (V.num * W.den) := by
    apply Nat.mul_left_cancel (pow_pos hprime.pos i.val)
    calc
      _ = p ^ j.val * W.num * (p ^ i.val * V.den) := by ring
      _ = p ^ j'.val * V.num * (p ^ i.val * W.den) := he
      _ = _ := by ring
  have hW := W.avoid p (mem_insert_self _ _) hprime
  have hV := V.avoid p (mem_insert_self _ _) hprime
  apply Fin.ext
  exact le_antisymm
    (exponent_le hprime.pos (fun h => (hprime.dvd_mul.mp h).elim hV.1 hW.2) he'.symm)
    (exponent_le hprime.pos (fun h => (hprime.dvd_mul.mp h).elim hW.1 hV.2) he')

end PathRatio
end DigitChanges
