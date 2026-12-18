import DigitChanges.Precision
import DigitChanges.SelectionGrouping
import DigitChanges.MovingAtoms

/-! Recovering two complementary pairs from a long group, including
the passage to exact polynomial identities and exclusion of a 1+3 split. -/

namespace DigitChanges.LocalCount
open Finset
open scoped Classical
noncomputable section
variable {K r h : ℕ} {p : ℝ}

private def expOf (a : Atom K r) := a.1.val
private theorem exp_inj : Function.Injective (expOf (K := K) (r := r)) :=
  fun _ _ he => Subtype.ext (Fin.ext he)

private theorem bounded_image {T : Finset (Atom K r)} (hc : T.card = 4) :
    BoundedSet r (2*(K/1000)+4) (T.image expOf) := by
  refine ⟨card_image_le.trans hc.le,?_⟩
  intro i hi
  obtain ⟨a,_,rfl⟩ := mem_image.mp hi
  exact ⟨a.property.imp_left And.right,Nat.le_of_lt_succ a.1.isLt⟩

private theorem pullback_partition {T : Finset (Atom K r)} {P Q : Finset ℕ}
    (he : T.image expOf = P ∪ Q) (hd : Disjoint P Q) :
    ∃ X Y : Finset (Atom K r), X ∪ Y = T ∧ Disjoint X Y ∧ X.image expOf = P ∧ Y.image expOf = Q := by
  have hsub {B : Finset ℕ} (hb : B ⊆ P ∪ Q) :
      (T.filter (fun i => expOf i ∈ B)).image expOf = B := by
    ext i
    constructor
    · intro hi
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
      exact (mem_filter.mp ha).2
    · intro hi
      have hj : i ∈ T.image expOf := he.symm ▸ hb hi
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hj
      exact mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,hi⟩,rfl⟩
  refine ⟨_,_,?_,?_,hsub (subset_union_left),hsub (subset_union_right)⟩
  · ext a
    have hh : a ∈ T → expOf a ∈ P ∪ Q := fun ha => he ▸ mem_image_of_mem _ ha
    simp only [mem_union,mem_filter] at *
    tauto
  · rw [disjoint_left]
    exact fun a ha hb => disjoint_left.mp hd (mem_filter.mp ha).2 (mem_filter.mp hb).2

theorem scale_dominance (hK : 10000 ≤ K) (hp : 5 ≤ p) (hh : h ∈ levels K)
    {d : ℕ} (hd : d ≤ K/200+5) :
    4 * (40 * (1/p^h)) * p^(2*(K/1000)+4+d) < 1 := by
  have hp1 : 1 ≤ p := by linarith
  have hlow := (mem_Icc.mp hh).1
  unfold lower at hlow
  let m := 2*(K/1000)+4+d
  have hgap : m + 4 ≤ h := by unfold m; omega
  have he : 160*p^m < p^h := by
    calc
      _ < p^4*p^m := by
        apply mul_lt_mul_of_pos_right _ (by positivity)
        exact lt_of_lt_of_le (by norm_num : (160:ℝ) < 5^4) (by gcongr)
      _ = p^(4+m) := (pow_add _ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ hp1 (by omega)
  change 4 * (40 * (1/p^h)) * p^m < 1
  field_simp
  linarith

private theorem paired_card {V : Type*} [Fintype V] [DecidableEq V]
    {X Y T : Finset V} {σ : Finset V → ℝ} {loc : Finset ℝ} {x y η δ : ℝ}
    (hη : 0 < η) (hx : x ∈ loc) (hy : y ∈ loc) (hxy : y ≤ x) (hy' : 35*η < y)
    (hσ : σ ∅ = 0) (hx' : |x-σ X| ≤ 35*η) (hy'' : |y-σ Y| ≤ 35*η)
    (he : X ∪ Y = T) (hd : Disjoint X Y) (hT : T.card = 4) (h₀ : T ∉ D₀ loc σ δ η) :
    X.card = 2 ∧ Y.card = 2 := by
  have hsum : X.card + Y.card = 4 := by rw [← card_union_of_disjoint hd,he,hT]
  have h₁ : X.card ≠ 0 := by
    intro hn
    rw [card_eq_zero.mp hn,hσ,sub_zero] at hx'
    linarith [le_abs_self x]
  have h₂ : Y.card ≠ 0 := by
    intro hn
    rw [card_eq_zero.mp hn,hσ,sub_zero] at hy''
    linarith [le_abs_self y]
  have h₃ : X.card ≠ 3 := fun hn => (D₀_avoid h₀ hT hx).2 X
    (he ▸ subset_union_left) hn |>.not_ge (by linarith)
  have h₄ : Y.card ≠ 3 := fun hn => (D₀_avoid h₀ hT hy).2 Y
    (he ▸ subset_union_right) hn |>.not_ge (by linarith)
  omega

theorem scale_ratio (hK : 10000 ≤ K) (hp : 5 ≤ p) (hh : h ∈ levels K) :
    100*(1/p^h) ≤ 1/p^(K/250) := by
  have hp1 : 1 ≤ p := by linarith
  have hlow := (mem_Icc.mp hh).1
  unfold lower at hlow
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),mul_one,one_mul]
  calc
    _ ≤ p^3*p^(K/250) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact le_trans (by norm_num : (100:ℝ) ≤ 5^3) (by gcongr)
    _ = p^(3+K/250) := (pow_add _ _ _).symm
    _ ≤ _ := pow_le_pow_right₀ hp1 (by omega)

theorem center_window (hK : 10000 ≤ K) (hp : 5 ≤ p) (hr : 30 < r) (hr' : r+30 < period)
    (w : ℕ → ℝ) (hw : ∀ i, 1/3 ≤ w i ∧ w i ≤ 3*p) (hh : h ∈ levels K)
    (T : Finset (Atom K r)) (hT : T.card = 4) :
    0 ≤ center p w T - 10*(1/p^h) ∧ center p w T + 10*(1/p^h) ≤ 10*p^2 := by
  have hlow := center_sep hK hp hr hr' w hw T ∅ hT.le (by simp)
    (by intro he; simp [he] at hT)
  have hnn : 0 ≤ center p w T :=
    sum_nonneg fun i _ => div_nonneg (by linarith [(hw i.1.val).1]) (by positivity)
  rw [show center p w (∅ : Finset (Atom K r)) = 0 by simp [center],sub_zero,
    abs_of_nonneg hnn] at hlow
  have hhigh : center p w T ≤ 12*p := by
    calc
      _ ≤ ∑ _ ∈ T, 3*p := by
        refine sum_le_sum ?_
        intro i _
        exact (div_le_self (by linarith [(hw i.1.val).1] : 0 ≤ w i.1.val)
          (one_le_pow₀ (by linarith : 1 ≤ p))).trans (hw _).2
      _ = _ := by rw [sum_const,hT]; norm_num; ring
  have hrt := scale_ratio hK hp hh
  have hη : 0 < 1/p^h := by positivity
  have hη' : 1/p^h ≤ 1 := div_le_self (by norm_num) (one_le_pow₀ (by linarith))
  exact ⟨by linarith,by nlinarith⟩

theorem LongGroup.split (hK : 10000 ≤ K) (hp : 5 ≤ p) (hr : 30 < r) (hr' : r+30 < period)
    (w : ℕ → ℝ) (hw : ∀ i, 1/3 ≤ w i ∧ w i ≤ 3*p)
    (hw' : ∀ i u : ℕ, period ∣ u → w (i+u) = w i) (hh : h ∈ levels K)
    {x y : ℝ} {T : Finset (Atom K r)} (L : LongGroup K (center p w) p (1/p^h) x y T) :
    ∃ X Y : Finset (Atom K r), X ∪ Y = T ∧ Disjoint X Y ∧
      |x - center p w X| ≤ 35*(1/p^h) ∧ |y - center p w Y| ≤ 35*(1/p^h) := by
  let B := fun u => (L.S u).image expOf
  have hv : ∀ Z : Finset (Atom K r), valSum p w (Z.image expOf) = center p w Z := by
    intro Z
    unfold valSum
    rw [sum_image exp_inj.injOn]
    rfl
  have happrox (u) (hu : u ∈ L.I) : |x+L.t/p^u-valSum p w (B u)| ≤ 10*(1/p^h) := by
    unfold B
    rw [hv]
    exact L.approx u hu
  have e₀ := happrox 0 L.zero
  rw [pow_zero,div_one] at e₀
  have ed := happrox L.d L.last
  obtain ⟨P,Q,hpq⟩ := split_atoms hp hr hr' w hw hw' L.I L.size L.zero L.hd L.last L.shifts B
    (fun u hu => bounded_image (L.four u hu)) (by
      intro u hu
      refine lt_of_le_of_lt ?_ (scale_dominance hK hp hh L.bound)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (eliminate_real hp e₀ (happrox u hu) ed) (by norm_num))
        (by positivity))
  rw [(hpq 0 L.zero).2.2,pow_zero,div_one] at e₀
  rw [(hpq L.d L.last).2.2] at ed
  obtain ⟨hx,hy⟩ := recover_real hp L.hd e₀ ed
  obtain ⟨u,hu,hT,hy'⟩ := L.current
  obtain ⟨he,hd,_⟩ := hpq u hu
  unfold B at he
  rw [hT] at he
  obtain ⟨X,Y,hs,hdis,hX,hY⟩ := pullback_partition he hd
  refine ⟨X,Y,hs,hdis,?_,?_⟩
  · rwa [← hv X,hX]
  · rw [← hv Y,hY,eval_shift (fun i => hw' i u (L.shifts u hu).1),← hy']
    exact (hy u).trans (by linarith [show 0 < 1/p^h by positivity])

/-- Every sorted representation outside the two exceptional families
is close to complementary two-element subsets. -/
theorem recover_pairs {R : Type*} [CommRing R] {F : Jumps R} {A : ℝ} {v : R}
    (hF : F.Pattern p A v) (hA : A ∈ Set.Icc (1:ℝ) 2)
    (hK : 10000 ≤ K) (hp : 5 ≤ p) (hr : 30 < r) (hr' : r+30 < period)
    (w : ℕ → ℝ) (hw : ∀ i, 1/3 ≤ w i ∧ w i ≤ 3*p)
    (hw' : ∀ i u : ℕ, period ∣ u → w (i+u) = w i) (hh : h ∈ levels K)
    {x y : ℝ} {T : Finset (Atom K r)} (hT : T.card = 4)
    (h₀ : T ∉ D₀ (F.truncated p K v).loc (center p w) (1/p^(K/250)) (1/p^h))
    (h₁ : T ∉ D₁ K F.loc (center p w) p (1/p^h))
    (hx : x ∈ (F.truncated p K v).loc) (hy : y ∈ (F.truncated p K v).loc)
    (hyx : y ≤ x) (hxy : |x+y-center p w T| ≤ 10*(1/p^h)) :
    ∃ X Y : Finset (Atom K r), X ∪ Y = T ∧ Disjoint X Y ∧ X.card = 2 ∧ Y.card = 2 ∧
      |x-center p w X| ≤ 35*(1/p^h) ∧ |y-center p w Y| ≤ 35*(1/p^h) := by
  have hratio := scale_ratio hK hp hh
  have hη : 0 < 1/p^h := by positivity
  have hs (S T' : Finset (Atom K r)) (hS : S.card = 4) (hT' : T'.card = 4) (hn : S ≠ T') :
      20*(1/p^h) < |center p w S - center p w T'| := by
    linarith [center_sep hK hp hr hr' w hw S T' hS.le hT'.le hn]
  obtain ⟨hpos,⟨L⟩⟩ := group_of_representation hF hp hA hK hratio hT h₀ h₁ hs hx hy hyx hxy
  obtain ⟨X,Y,he,hd,hX,hY⟩ := L.split hK hp hr hr' w hw hw' hh
  obtain ⟨cx,cy⟩ := paired_card hη hx hy hyx hpos (by simp [center]) hX hY he hd hT h₀
  exact ⟨X,Y,he,hd,cx,cy,hX,hY⟩

#print axioms LongGroup.split
#print axioms recover_pairs

end
end DigitChanges.LocalCount
