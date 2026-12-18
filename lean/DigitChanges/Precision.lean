import DigitChanges.Separation
import DigitChanges.LocalExtra
import DigitChanges.LocalShadow

noncomputable section
namespace DigitChanges.LocalCount
open Finset
open scoped Classical

def factor (z : ℝ × ℝ) (i : ℕ) : ℝ := if i % period = 0 then z.1 else z.2

theorem factor_shift (z : ℝ × ℝ) (i u : ℕ) (hu : period ∣ u) :
    factor z (i+u) = factor z i := by
  simp only [factor,Nat.add_mod, Nat.mod_eq_zero_of_dvd hu,add_zero,Nat.mod_mod]

variable {K r : ℕ}

def center (p : ℝ) (w : ℕ → ℝ) (S : Finset (Atom K r)) :=
  ∑ i∈S, w i.1.val / p^i.1.val

def edgeWeight {R : Type*} [CommRing R] (H : Jumps R) (p : ℝ) (w : ℕ → ℝ) (h : ℕ)
    (i j : Atom K r) :=
  H.mass (fun x => |x - center p w {i,j}| < (1/p^h)/1000)

theorem center_sep {p : ℝ} (hK : 10000 ≤ K) (hp : 5 ≤ p) (hr : 30 < r)
    (hr' : r+30 < period) (w : ℕ → ℝ) (hw : ∀ i, 1/3 ≤ w i ∧ w i ≤ 3*p)
    (A B : Finset (Atom K r)) (ha : A.card ≤ 4) (hb : B.card ≤ 4) (hne : A ≠ B) :
    10*(1/p^(K/250)) < |center p w A - center p w B| := by
  have h := atom_separation hp hr hr' w hw A B ha hb hne
  have hp0 : 0 < p := by linarith
  have hc : 5^3 * p^(2*(K/1000)+4) ≤ p^(K/250) := by
    calc
      _ ≤ p^3 * p^(2*(K/1000)+4) := by gcongr
      _ = p^(3+(2*(K/1000)+4)) := (pow_add _ _ _).symm
      _ ≤ _ := by gcongr <;> first | omega | linarith
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
  unfold center
  have hh := mul_le_mul_of_nonneg_left hc
    (abs_nonneg ((∑ i ∈ A, w i.1.val / p^i.1.val) - ∑ i ∈ B, w i.1.val / p^i.1.val))
  linarith only [hh,h]
end DigitChanges.LocalCount
