import DigitChanges.LocalAdmissible
import DigitChanges.LocalClearance

/-! Changing the fundamental interval without changing the truncated square
on the observation window. The two wraparound cases telescope in opposite
directions, and their missing boundary terms change the boundary value v. -/

noncomputable section
namespace DigitChanges
namespace Jumps
open Finset
variable {R : Type*} [CommRing R] {p A B : ℝ} {F : Jumps R} {v : R}

private def move (p B x : ℝ) := if x < B then p*x else if p*B ≤ x then x/p else x
private def back (p A y : ℝ) := if y < A then p*y else if p*A ≤ y then y/p else y
private def offset (p B x : ℝ) (w : R) := if x < B ∨ p*B ≤ x then w else 0
private def newWeight (p B x : ℝ) (w : R) := if x < B ∨ p*B ≤ x then -w else w

private theorem inverse_move (h : F.Pattern p A v) (hp : 5 ≤ p) {x : ℝ} (hx : x ∈ F.loc) :
    back p A (move p B x) = x := by
  obtain ⟨ha,hb⟩ := h.interior x hx
  have hp0 : 0 < p := by linarith
  have hx₀ := F.nonneg x hx
  unfold move back
  split
  · rw [ite_eq_right (by nlinarith : ¬ p*x < A),
      ite_eq_left (mul_le_mul_of_nonneg_left ha.le hp0.le), mul_div_cancel_left₀ _ hp0.ne']
  · split
    · rw [ite_eq_left ((div_lt_iff₀' hp0).mpr hb), mul_div_cancel₀ _ hp0.ne']
    · rw [ite_eq_right ha.not_gt, ite_eq_right hb.not_ge]

private def relocate (F : Jumps R) (p A B : ℝ) (hp : 0 < p) : Jumps R where
  loc := F.loc.image (move p B)
  weight y := newWeight p B (back p A y) (F.weight (back p A y))
  nonneg := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    have := F.nonneg x hx
    unfold move
    split_ifs <;> positivity

private theorem move_inj (h : F.Pattern p A v) (hp : 5 ≤ p) :
    Set.InjOn (move p B) (F.loc : Set ℝ) := by
  intro x hx y hy he
  exact (inverse_move h hp hx).symm.trans
    ((congrArg (back p A) he).trans (inverse_move h hp hy))

private theorem relocated_sum (h : F.Pattern p A v) (hp : 5 ≤ p) (B : ℝ)
    (u : ℝ → R → R) :
    let H := relocate F p A B (by linarith)
    ∑ y ∈ H.loc, u y (H.weight y) =
      ∑ x ∈ F.loc, u (move p B x) (newWeight p B x (F.weight x)) := by
  dsimp [relocate]
  rw [sum_image (move_inj h hp)]
  refine sum_congr rfl ?_
  intro x hx
  rw [inverse_move h hp hx]

private theorem relocated_balance (h : F.Pattern p A v) (hp : 5 ≤ p) (B : ℝ) :
    let H := relocate F p A B (by linarith)
    let v' := v + ∑ x ∈ F.loc, offset p B x (F.weight x)
    v' + H.total = -v' := by
  have ht := relocated_sum h hp B (fun _ w => w)
  have hw : ∀ x : ℝ, newWeight p B x (F.weight x) =
      F.weight x - (offset p B x (F.weight x) + offset p B x (F.weight x)) := by
    intro x
    unfold newWeight offset
    split <;> ring
  dsimp [total]
  rw [ht]
  simp only [hw,sum_sub_distrib,sum_add_distrib]
  have hb := h.balance
  unfold total at hb
  linear_combination hb

private theorem relocated_clear (h : F.Pattern p A v) (hp : 5 ≤ p)
    (hA : A ∈ Set.Icc (1:ℝ) 2) (hB : B ∈ Set.Icc (1:ℝ) 2)
    (hc : ∀ x ∈ F.loc, ∀ j : ℤ,
      clearance F.loc.card ≤ |p^j*x-B| ∧ clearance F.loc.card ≤ |p^j*x-p*B|) :
    ∀ y ∈ (relocate F p A B (by linarith)).loc,
      B + clearance F.loc.card ≤ y ∧ y + clearance F.loc.card ≤ p*B := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  have hclear : ∀ j : ℤ, B ≤ p^j*x → p^j*x ≤ p*B →
      B + clearance F.loc.card ≤ p^j*x ∧ p^j*x + clearance F.loc.card ≤ p*B := by
    intro j hj hk
    obtain ⟨hl,hr⟩ := hc x hx j
    rw [abs_of_nonneg (sub_nonneg.mpr hj)] at hl
    rw [abs_of_nonpos (sub_nonpos.mpr hk)] at hr
    constructor <;> linarith
  obtain ⟨ha,hb⟩ := h.interior x hx
  have hp0 : 0 < p := by linarith
  unfold move
  split
  · have hh := hclear 1
    rw [zpow_one] at hh
    exact hh (by nlinarith [hA.1,hB.2]) (by gcongr)
  · split
    · have hh := hclear (-1)
      rw [zpow_neg_one, inv_mul_eq_div] at hh
      exact hh ((le_div_iff₀' hp0).mpr (by assumption))
        (le_trans ((div_lt_iff₀' hp0).mpr hb).le (by nlinarith [hA.2,hB.1]))
    · have hh := hclear 0
      rw [zpow_zero,one_mul] at hh
      exact hh (by linarith) (by linarith)

private def term (p t x : ℝ) (w : R) (i : ℤ) : R :=
  if p^i*x ≤ t then alt i * w else 0

private theorem term_succ (hp : 0 < p) (t x : ℝ) (w : R) (i : ℤ) :
    term p t (p*x) (-w) i = term p t x w (i+1) := by
  unfold term
  rw [zpow_add_one₀ hp.ne', mul_assoc, alt_succ, neg_mul, mul_neg]

private theorem term_shift {t x : ℝ} {K : ℕ} (hp : 5 ≤ p)
    (ht : cut p K ≤ t) (ht' : t ≤ 10*p^2) (hx : 1 ≤ x) (hx' : x ≤ 2) (w : R) :
    ∑ i ∈ tiles K, term p t (p*x) (-w) i =
      (∑ i ∈ tiles K, term p t x w i) - alt (-2*(K:ℤ)-1) * w := by
  let a := -2*(K:ℤ)-1
  have hp0 : 0 < p := by linarith
  have hl : p^a*x ≤ t := by
    calc
      p^a*x ≤ p^a*p := by gcongr; linarith
      _ = p^(a+1) := (zpow_add_one₀ hp0.ne' a).symm
      _ = cut p K := by
        rw [show a+1 = -((2*K:ℕ):ℤ) by unfold a; omega,
          zpow_neg, zpow_natCast, cut, one_div]
      _ ≤ t := ht
  have hh : t < p^(4:ℤ)*x := by
    have h₂ : 10 < p^2 := by nlinarith
    have h₄ : 10*p^2 < p^4 := by
      nlinarith [mul_lt_mul_of_pos_right h₂ (show 0 < p^2 by positivity)]
    exact (ht'.trans_lt h₄).trans_le
      (by norm_num; exact le_mul_of_one_le_right (by positivity) hx)
  have he := telescope_int (term p t x w) (show a ≤ 4 by unfold a; omega)
  rw [sum_sub_distrib, show term p t x w 4 = 0 from ite_eq_right hh.not_ge,
      show term p t x w a = alt a * w from ite_eq_left hl] at he
  simp only [term_succ hp0]
  exact sub_eq_iff_eq_add.mp he |>.trans (by unfold tiles a; ring)

/-- The old and new representatives of one orbit differ by a boundary term. -/
private theorem term_move {t x : ℝ} {K : ℕ} (hp : 5 ≤ p)
    (ht : cut p K ≤ t) (ht' : t ≤ 10*p^2) (hx : 1 ≤ x) (hx' : x ≤ p*2)
    (hB : B ∈ Set.Icc (1:ℝ) 2) (w : R) :
    ∑ i ∈ tiles K, term p t (move p B x) (newWeight p B x w) i =
      (∑ i ∈ tiles K, term p t x w i) - alt (-2*(K:ℤ)-1) * offset p B x w := by
  have hp0 : 0 < p := by linarith
  unfold move newWeight offset
  by_cases hlo : x < B
  · simp only [hlo,true_or,↓reduceIte]
    exact term_shift hp ht ht' hx (by linarith [hB.2]) w
  by_cases hhi : p*B ≤ x
  · simp only [hlo,hhi,or_true,↓reduceIte]
    have h₁ : 1 ≤ x/p := (le_div_iff₀' hp0).mpr (by nlinarith [hB.1])
    have h₂ := (div_le_iff₀' hp0).mpr hx'
    have hh := term_shift hp ht ht' h₁ h₂ (-w)
    rw [mul_div_cancel₀ _ hp0.ne', neg_neg, mul_neg, sub_neg_eq_add] at hh
    exact eq_sub_iff_add_eq.mpr hh.symm
  · simp [hlo,hhi]

private theorem step_by_orbit {t : ℝ} {K : ℕ} (H : Jumps R)
    (hp : 0 < p) (w : R) (ht : cut p K ≤ t) :
    (H.truncated p K w).step t = alt (-2*(K:ℤ)-1)*w +
      ∑ x ∈ H.loc, ∑ i ∈ tiles K, term p t x (H.weight x) i := by
  rw [H.truncated_step hp w ht, sum_comm (s := H.loc)]
  congr 1
  refine sum_congr rfl ?_
  intro i _
  simp only [term,step,mul_sum,mul_ite,mul_zero,le_div_iff₀' (show 0 < p^i by positivity)]

private theorem relocated_step {t : ℝ} {K : ℕ} (h : F.Pattern p A v) (hp : 5 ≤ p)
    (hA : A ∈ Set.Icc (1:ℝ) 2) (hB : B ∈ Set.Icc (1:ℝ) 2) (ht' : t ≤ 10*p^2) :
    let H := relocate F p A B (by linarith)
    let v' := v + ∑ x ∈ F.loc, offset p B x (F.weight x)
    (H.truncated p K v').step t = (F.truncated p K v).step t := by
  intro H v'
  by_cases ht : cut p K ≤ t
  · have hp0 : 0 < p := by linarith
    rw [step_by_orbit H hp0 v' ht,step_by_orbit F hp0 v ht]
    have ht₁ := relocated_sum h hp B (fun x w => ∑ i ∈ tiles K, term p t x w i)
    rw [ht₁]
    have he := sum_congr (s₁ := F.loc) rfl (fun x hx => term_move hp ht ht'
      (hA.1.trans (h.interior x hx).1.le)
      ((h.interior x hx).2.le.trans (mul_le_mul_of_nonneg_left hA.2 hp0.le)) hB (F.weight x))
    rw [he,sum_sub_distrib,← mul_sum]
    unfold v'
    ring
  · rw [H.truncated_zero v' (lt_of_not_ge ht),F.truncated_zero v (lt_of_not_ge ht)]

theorem square_of_step_eq {H J : Jumps R} {M : ℝ}
    (hs : ∀ t ≤ M, H.step t = J.step t) {t : ℝ} (ht : t ≤ M) :
    H.conv H t = J.conv J t := by
  have hc : ∀ T : Jumps R, T.conv H t = T.conv J t := by
    intro T
    refine sum_congr rfl ?_
    intro x hx
    rw [hs _ ((sub_le_self t (T.nonneg x hx)).trans ht)]
  rw [hc H,H.conv_comm J,hc J]

theorem Pattern.normalize {K : ℕ} {a : R} (h : F.Pattern p A v) (hp : 5 ≤ p)
    (hA : A ∈ Set.Icc (1:ℝ) 2)
    (hbase : discrepancy (10*p^2) ((F.truncated p K v).conv (F.truncated p K v))
      (fun _ => a) ≤ 1 / p^K) :
    ∃ H : Jumps R, ∃ B : ℝ, ∃ v' : R, B ∈ Set.Icc (1:ℝ) 2 ∧
      H.loc.card = F.loc.card ∧ H.Pattern p B v' ∧
      (∀ x ∈ H.loc, B + clearance H.loc.card ≤ x ∧ x + clearance H.loc.card ≤ p*B) ∧
      discrepancy (10*p^2) ((H.truncated p K v').conv (H.truncated p K v'))
        (fun _ => a) ≤ 1 / p^K := by
  obtain ⟨B,hB,hc⟩ := h.clear hp hA
  let H := relocate F p A B (by linarith)
  let v' := v + ∑ x ∈ F.loc, offset p B x (F.weight x)
  have hsize : H.loc.card = F.loc.card := card_image_iff.mpr (move_inj h hp)
  have hh := relocated_clear h hp hA hB hc
  refine ⟨H,B,v',hB,hsize,⟨?_,relocated_balance h hp B⟩,by rw [hsize]; exact hh,?_⟩
  · intro x hx
    obtain ⟨hl,hr⟩ := hh x hx
    have := clearance_pos F.loc.card
    constructor <;> linarith
  · have he : bad (10*p^2) ((H.truncated p K v').conv (H.truncated p K v')) (fun _ => a)
        = bad (10*p^2) ((F.truncated p K v).conv (F.truncated p K v)) (fun _ => a) := by
      ext t
      by_cases ht : t ≤ 10*p^2
      · have hh' : ∀ z ≤ 10*p^2, (H.truncated p K v').step z = (F.truncated p K v).step z :=
          fun _ hz => relocated_step h hp hA hB hz
        simp only [bad,Set.mem_ofPred_eq,square_of_step_eq hh' ht]
      · simp [bad,ht]
    unfold discrepancy
    rw [he]
    exact hbase

end Jumps

theorem LocalAdmissible.normalized {K m : ℕ} (h : LocalAdmissible K m) :
    ∃ p : ℕ, Nat.Prime p ∧ 5 ≤ p ∧ ∃ F : Jumps (ZMod p), ∃ A : ℝ, ∃ v a : ZMod p,
      A ∈ Set.Icc (1 : ℝ) 2 ∧ a ≠ 0 ∧ F.loc.card = m ∧ F.Pattern p A v ∧
      (∀ x ∈ F.loc, A + Jumps.clearance F.loc.card ≤ x ∧ x + Jumps.clearance F.loc.card ≤ p*A) ∧
      discrepancy (10*(p : ℝ)^2) ((F.truncated p K v).conv (F.truncated p K v))
        (fun _ => a) ≤ 1/(p : ℝ)^K := by
  obtain ⟨p,hp,hp5,F,A,v,a,hA,ha,rfl,hF,hbase⟩ := h
  obtain ⟨H,B,v',hB,hsize,hH,hclear,he⟩ := hF.normalize (by exact_mod_cast hp5) hA hbase
  exact ⟨p,hp,hp5,H,B,v',a,hB,ha,hsize,hH,hclear,he⟩

#print axioms Jumps.Pattern.normalize
#print axioms LocalAdmissible.normalized

end DigitChanges
