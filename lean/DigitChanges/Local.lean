import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic

/-! Finite jump data on a bounded observation interval, and convolution error. -/

noncomputable section
open MeasureTheory
namespace DigitChanges

/-- Weighted locations. Zero entries are permitted when making upper estimates. -/
structure Jumps (R : Type*) where
  loc : Finset ℝ
  weight : ℝ → R
  nonneg : ∀ x ∈ loc, 0 ≤ x

variable {R : Type*}

def bad (M : ℝ) (f g : ℝ → R) : Set ℝ :=
  {t | t ∈ Set.Icc 0 M ∧ f t ≠ g t}

def discrepancy (M : ℝ) (f g : ℝ → R) : ℝ := volume.real (bad M f g)

theorem bad_finite (M : ℝ) (f g : ℝ → R) : volume (bad M f g) < ⊤ :=
  measure_lt_top_mono (fun _ h => h.1) measure_Icc_lt_top

theorem discrepancy_nonneg (M : ℝ) (f g : ℝ → R) : 0 ≤ discrepancy M f g :=
  measureReal_nonneg

theorem discrepancy_symm (M : ℝ) (f g : ℝ → R) :
    discrepancy M f g = discrepancy M g f := by
  unfold discrepancy bad
  simp only [ne_comm (a := f _)]

theorem discrepancy_triangle (M : ℝ) (f g h : ℝ → R) :
    discrepancy M f h ≤ discrepancy M f g + discrepancy M g h := by
  have hsub : bad M f h ⊆ bad M f g ∪ bad M g h := by
    intro t ht
    by_cases e : f t = g t
    · exact Or.inr ⟨ht.1, fun e' => ht.2 (e.trans e')⟩
    · exact Or.inl ⟨ht.1, e⟩
  exact (measureReal_mono hsub
    (measure_union_lt_top (bad_finite M f g) (bad_finite M g h)).ne).trans
    (measureReal_union_le _ _)

/-- An interval longer than the entire exceptional set has a good interior point. -/
theorem exists_agree {M l r : ℝ} {f g : ℝ → R}
    (hl : 0 ≤ l) (hr : r ≤ M) (he : discrepancy M f g < r - l) :
    ∃ t ∈ Set.Ioo l r, f t = g t := by
  by_contra! hn
  have hsub : Set.Ioo l r ⊆ bad M f g :=
    fun t ht => ⟨⟨hl.trans ht.1.le, ht.2.le.trans hr⟩, hn t ht⟩
  have hle : volume.real (Set.Ioo l r) ≤ discrepancy M f g :=
    measureReal_mono hsub (bad_finite M f g).ne
  rw [Real.volume_real_Ioo_of_le (sub_nonneg.mp
    ((discrepancy_nonneg M f g).trans he.le))] at hle
  exact he.not_ge hle

namespace Jumps
variable [CommRing R] (F G H : Jumps R)

def step (t : ℝ) : R := ∑ x ∈ F.loc, if x ≤ t then F.weight x else 0

def conv (t : ℝ) : R := ∑ x ∈ F.loc, F.weight x * G.step (t - x)

theorem step_neg {t : ℝ} (ht : t < 0) : F.step t = 0 := by
  exact Finset.sum_eq_zero (fun x hx => ite_eq_right (ht.trans_le (F.nonneg x hx)).not_ge)

theorem conv_double (t : ℝ) :
    F.conv G t = ∑ x ∈ F.loc, ∑ y ∈ G.loc,
      if x + y ≤ t then F.weight x * G.weight y else 0 := by
  simp only [conv, step, Finset.mul_sum, mul_ite, mul_zero, le_sub_iff_add_le']

theorem conv_comm : F.conv G = G.conv F := by
  funext t
  rw [conv_double, conv_double, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y hy
  apply Finset.sum_congr rfl
  intro x hx
  rw [add_comm x y, mul_comm]

/-- The translates needed for one fixed convolution factor. -/
theorem conv_lip_left (M : ℝ) :
    discrepancy M (F.conv G) (F.conv H) ≤ F.loc.card * discrepancy M G.step H.step := by
  let B := bad M G.step H.step
  let E (x : ℝ) := (fun t : ℝ => t + -x) ⁻¹' B
  have hvol (x : ℝ) : volume (E x) = volume B :=
    measure_preimage_add_right volume (-x) B
  have hfin : volume (⋃ x ∈ F.loc, E x) < ⊤ := by
    apply measure_biUnion_lt_top F.loc.finite_toSet
    intro x _
    rw [hvol]
    exact bad_finite _ _ _
  have hsub : bad M (F.conv G) (F.conv H) ⊆ ⋃ x ∈ F.loc, E x := by
    intro t ht
    by_contra hn
    refine ht.2 (Finset.sum_congr rfl ?_)
    intro x hx
    have hE : t ∉ E x :=
      fun h => hn (Set.mem_biUnion hx h)
    congr 1
    by_cases hx0 : t - x < 0
    · rw [G.step_neg hx0, H.step_neg hx0]
    · by_contra hne
      refine hE ?_
      change t + -x ∈ bad M G.step H.step
      rw [← sub_eq_add_neg]
      exact ⟨⟨not_lt.mp hx0, (sub_le_self _ (F.nonneg x hx)).trans ht.1.2⟩, hne⟩
  refine (measureReal_mono hsub hfin.ne).trans ?_
  refine (measureReal_biUnion_finset_le F.loc E).trans ?_
  simp only [measureReal_def, hvol, Finset.sum_const, nsmul_eq_mul]
  exact le_rfl

/-- Equation (lip), with no regularity or measurability assumptions on the weights. -/
theorem conv_lip (M : ℝ) :
    discrepancy M (F.conv F) (G.conv G) ≤
      (F.loc.card + G.loc.card : ℝ) * discrepancy M F.step G.step := by
  refine (discrepancy_triangle M _ (F.conv G) _).trans ?_
  rw [add_mul]
  apply add_le_add (F.conv_lip_left F G M)
  rw [F.conv_comm G]
  exact G.conv_lip_left F G M

end Jumps
end DigitChanges
