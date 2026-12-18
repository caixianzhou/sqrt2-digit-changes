import DigitChanges.LocalTruncate

/-! Rescaling the input step function and iterating approximate anti-dilation. -/
noncomputable section
namespace DigitChanges
open Finset MeasureTheory
variable {R : Type*} {T M X p η : ℝ}

theorem preimage_volume_real {s : Set ℝ} (hT : 0 < T) :
    volume.real ((T * ·) ⁻¹' s) = T⁻¹ * volume.real s := by
  simp only [measureReal_def, Real.volume_preimage_mul_left hT.ne', ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hT.le), abs_of_pos (inv_pos.mpr hT)]

theorem preimage_volume_lt_top {s : Set ℝ} (hT : 0 < T) (hs : volume s < ⊤) :
    volume ((T * ·) ⁻¹' s) < ⊤ := by
  rw [Real.volume_preimage_mul_left hT.ne']
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hs

theorem discrepancy_dilate (f g : ℝ → R) (hT : 0 < T) (hX : T*M ≤ X) :
    discrepancy M (fun t => f (T*t)) (fun t => g (T*t)) ≤
      T⁻¹ * discrepancy X f g := by
  unfold discrepancy
  rw [← preimage_volume_real hT]
  refine measureReal_mono ?_ (preimage_volume_lt_top hT (bad_finite _ _ _)).ne
  intro t ht
  exact ⟨⟨mul_nonneg hT.le ht.1.1,(mul_le_mul_of_nonneg_left ht.1.2 hT.le).trans hX⟩,ht.2⟩

theorem discrepancy_neg [AddGroup R] (M : ℝ) (f g : ℝ → R) :
    discrepancy M (fun t => -f t) (fun t => -g t) = discrepancy M f g := by
  simp [discrepancy,bad]

variable [CommRing R]

namespace Jumps
variable (f : Jumps R)

def dilate (hT : 0 < T) : Jumps R where
  loc := f.loc.image (fun x => x / T)
  weight x := f.weight (T*x)
  nonneg _ hx := by
    obtain ⟨x,hx',rfl⟩ := mem_image.mp hx
    exact div_nonneg (f.nonneg x hx') hT.le

omit [CommRing R] in
theorem dilate_card (hT : 0 < T) : (f.dilate hT).loc.card ≤ f.loc.card := card_image_le

theorem dilate_step (hT : 0 < T) (t : ℝ) : (f.dilate hT).step t = f.step (T*t) := by
  rw [step,dilate,sum_image]
  · apply sum_congr rfl
    intro x _
    simp only [mul_div_cancel₀ _ hT.ne', div_le_iff₀' hT]
  · intro x _ y _ h
    exact (div_left_inj' hT.ne').mp h

theorem dilate_conv (hT : 0 < T) (t : ℝ) :
    (f.dilate hT).conv (f.dilate hT) t = f.conv f (T*t) := by
  simp only [conv,dilate_step]
  rw [dilate,sum_image]
  · apply sum_congr rfl
    intro x _
    simp only [mul_sub, mul_div_cancel₀ _ hT.ne']
  · intro x _ y _ h
    exact (div_left_inj' hT.ne').mp h

theorem dilate_discrepancy (hT : 0 < T) (hX : T*M ≤ X)
    (hd : discrepancy X (fun t => f.step (p*t)) (fun t => -f.step t) ≤ η) :
    discrepancy M (fun t => (f.dilate hT).step (p*t))
      (fun t => -(f.dilate hT).step t) ≤ T⁻¹ * η := by
  simp only [dilate_step,mul_left_comm T p]
  exact (discrepancy_dilate (fun t => f.step (p*t)) (fun t => -f.step t)
    hT hX).trans (mul_le_mul_of_nonneg_left hd (by positivity))

theorem dilate_square (hT : 0 < T) (hX : T*M ≤ X)
    {a : R} (hc : discrepancy X (f.conv f) (fun _ => a) ≤ η) :
    discrepancy M ((f.dilate hT).conv (f.dilate hT)) (fun _ => a) ≤ T⁻¹ * η := by
  rw [show (f.dilate hT).conv (f.dilate hT) = fun t => f.conv f (T*t) from
    funext (f.dilate_conv hT)]
  exact (discrepancy_dilate (f.conv f) (fun _ => a) hT hX).trans
    (mul_le_mul_of_nonneg_left hc (by positivity))

/-- Pull back to every original column with at most i times the normalized
exceptional measure, absorbing the geometric decay into a coarser bound. -/
theorem pullback_discrepancy {i : ℕ} (hT : 0 < T) (hp : 1 ≤ p)
    (hX : T*p^i*(2*p) ≤ X)
    (hd : discrepancy X (fun t => f.step (p*t)) (fun t => -f.step t) ≤ η) :
    discrepancy (2*p) (fun t => f.step (T*p^i*t))
      (fun t => alt i * f.step (T*t)) ≤ (i:ℝ) * (T⁻¹ * η) := by
  have hp0 := zero_lt_one.trans_le hp
  have hη := (discrepancy_nonneg _ _ _).trans hd
  induction i with
  | zero =>
    have hz : (alt 0:R) = 1 := by simp [alt]
    simp [hz,discrepancy,bad]
  | succ i ih =>
    have ht : 0 < T*p^i := by positivity
    have hx : T*p^i*(2*p) ≤ X := by
      apply le_trans _ hX
      gcongr
      omega
    have hnext := f.dilate_discrepancy ht hx hd
    simp only [dilate_step, ← mul_assoc] at hnext
    have hnext' : (T*p^i)⁻¹ * η ≤ T⁻¹ * η := by
      exact mul_le_mul_of_nonneg_right
        (one_div_le_one_div_of_le hT (le_mul_of_one_le_right hT.le (one_le_pow₀ (n:=i) hp))
          |>.trans_eq' (one_div _) |>.trans_eq (one_div _)) hη
    push_cast
    simp only [alt_succ,neg_mul,pow_succ,← mul_assoc]
    refine (discrepancy_triangle _ _ (fun t => -f.step (T*p^i*t)) _).trans ?_
    rw [discrepancy_neg]
    linarith only [hnext,hnext',ih hx]

end Jumps
end DigitChanges
