import DigitChanges.LocalCoarse
import Mathlib.Data.ZMod.Basic

/-! The finite fundamental data form of the local hypothesis. -/

noncomputable section
open MeasureTheory
namespace DigitChanges

/-- Full prime, residue, normalized pattern and square estimate for one local instance. -/
def LocalAdmissible (K m : ℕ) : Prop :=
  ∃ p : ℕ, Nat.Prime p ∧ 5 ≤ p ∧ ∃ F : Jumps (ZMod p), ∃ A : ℝ, ∃ v a : ZMod p,
    A ∈ Set.Icc (1 : ℝ) 2 ∧ a ≠ 0 ∧ F.loc.card = m ∧ F.Pattern p A v ∧
    discrepancy (10*(p : ℝ)^2) ((F.truncated p K v).conv (F.truncated p K v))
      (fun _ => a) ≤ 1/(p : ℝ)^K

theorem Jumps.Pattern.card_pos {R : Type*} [CommRing R] [NoZeroDivisors R]
    {F : Jumps R} {p A : ℝ} {v a : R} {K : ℕ}
    (h : F.Pattern p A v) (h₂ : (2 : R) ≠ 0) (ha : a ≠ 0) (hp : 5 ≤ p)
    (hbase : discrepancy (10*p^2) ((F.truncated p K v).conv (F.truncated p K v))
      (fun _ => a) ≤ 1/p^K) : 0 < F.loc.card := by
  by_contra! hc
  have he : F.loc = ∅ := Finset.card_eq_zero.mp (by omega)
  have ht : F.total = 0 := by simp [Jumps.total,he]
  have hv : v = 0 := by
    apply (mul_eq_zero.mp (show (2 : R) * v = 0 from ?_)).resolve_left h₂
    have hb := h.balance
    rw [ht, add_zero] at hb
    rw [two_mul]
    exact eq_neg_iff_add_eq_zero.mp hb
  have hp0 : 0 < p := by linarith
  have himp : 1 / p^K ≤ 1 := one_div_le_one_div_of_le (by norm_num)
    (one_le_pow₀ (by linarith : 1 ≤ p)) |>.trans (by norm_num)
  obtain ⟨t,_,ht'⟩ := exists_agree (show (0 : ℝ) ≤ 0 by norm_num) (le_refl (10*p^2))
    (hbase.trans_lt (show 1/p^K < 10*p^2 - 0 by nlinarith))
  have hzero (x : ℝ) : (F.truncated p K v).step x = 0 := by
    by_cases hct : Jumps.cut p K ≤ x
    · rw [F.truncated_step hp0 _ hct]
      simp [hv,Jumps.step,he]
    · exact F.truncated_zero _ (lt_of_not_ge hct)
  simp [Jumps.conv,hzero] at ht'
  exact ha ht'.symm

theorem zmod_two_ne {p : ℕ} (hp : 5 ≤ p) : (2 : ZMod p) ≠ 0 := by
  have ht : ((2 : ℕ) : ZMod p) ≠ 0 := fun h =>
    (show ¬p ∣ 2 from Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
      ((ZMod.natCast_eq_zero_iff 2 p).mp h)
  simpa using ht

theorem LocalAdmissible.card_pos {K m : ℕ} (h : LocalAdmissible K m) : 0 < m := by
  obtain ⟨p,hp,hp5,F,A,v,a,_,ha,rfl,hF,hbase⟩ := h
  let : Fact p.Prime := ⟨hp⟩
  exact hF.card_pos (zmod_two_ne hp5) ha (by exact_mod_cast hp5) hbase

theorem Jumps.Pattern.admissible_coarse {K k p : ℕ} {F : Jumps (ZMod p)}
    {A : ℝ} {v a : ZMod p} (h : F.Pattern p A v)
    (hp : p.Prime) (hp5 : 5 ≤ p) (ha : a ≠ 0) (hA : A ∈ Set.Icc (1 : ℝ) 2)
    (hK : 1 ≤ K) (hm : F.loc.card ≤ K^5)
    (hlo : 30 * Real.logb p K + 20 ≤ k) (hhi : 16*k ≤ K)
    (hbase : discrepancy (10*(p : ℝ)^2) ((F.truncated p K v).conv (F.truncated p K v))
         (fun _ => a) ≤ 1 / (p : ℝ)^K) :
    LocalAdmissible (k/2) (F.coarsen (1 / (p : ℝ)^k)).loc.card := by
  let : Fact p.Prime := ⟨hp⟩
  have hp' : 5 ≤ (p : ℝ) := by exact_mod_cast hp5
  have hm0 := h.card_pos (zmod_two_ne hp5) ha hp' hbase
  exact ⟨p,hp,hp5,F.coarsen (1 / (p : ℝ)^k),A,v,a,hA,ha,rfl,h.coarsen _,
    h.decrease hp' hA hK hm hm0 hlo hhi hbase⟩

end DigitChanges
