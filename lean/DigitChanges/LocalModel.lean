import DigitChanges.LocalNormalize
import DigitChanges.Transfer

/-! The function formulation of the local jump bound in Section 3.
A locally finite right-continuous step function is given on each compact
subinterval of the positive axis by a finite right-continuous jump sum.
Its period count below is defined from the function itself. -/

noncomputable section
namespace DigitChanges
open Jumps

variable {R : Type*} [CommRing R] {G : ℝ → R} {p x : ℝ}

/-- Local step representation. There is no hypothesis on the value at zero. -/
def LocallyStepped (G : ℝ → R) : Prop :=
  ∀ u v : ℝ, 0 < u → u < v → ∃ F : Jumps R, ∀ t ∈ Set.Icc u v, G t = F.step t

/-- A point where the value differs from all sufficiently close values on the left. -/
def LeftJump (G : ℝ → R) (x : ℝ) : Prop :=
  ∃ a : ℝ, a < x ∧ ∀ t ∈ Set.Ioo a x, G t ≠ G x

/-- Count genuine jumps in the half-open interval [1,p). -/
def periodJumps (G : ℝ → R) (p : ℝ) : ℕ :=
  {x ∈ Set.Ico (1:ℝ) p | LeftJump G x}.ncard

/-- The positive-axis sign reversal used in the local theorem. -/
def Alternates (G : ℝ → R) (p : ℝ) : Prop := ∀ t : ℝ, 0 < t → G (p*t) = -G t

/-- The actual cutoff function. -/
def cutoffStep (G : ℝ → R) (p : ℝ) (K : ℕ) (t : ℝ) :=
  if Jumps.cut p K ≤ t then G t else 0

theorem Alternates.zpow (h : Alternates G p) (hp : 0 < p) (hx : 0 < x) (j : ℤ) :
    G (p^j*x) = alt j * G x := by
  induction j using Int.induction_on with
  | zero => simp [alt]
  | succ i ih =>
    rw [zpow_add_one₀ hp.ne',mul_comm _ p,mul_assoc,h _ (by positivity),ih,alt_succ,neg_mul]
  | pred i ih =>
    have he : p*(p^(-(i:ℤ)-1)*x) = p^(-(i:ℤ))*x := by
      rw [zpow_sub_one₀ hp.ne']
      field_simp
    have hh := h _ (by positivity : 0 < p^(-(i:ℤ)-1)*x)
    rw [he,ih] at hh
    have halt := alt_succ (R := R) (-(i:ℤ)-1)
    rw [sub_add_cancel] at halt
    rw [halt,neg_mul] at hh
    exact (neg_injective hh).symm

theorem Alternates.jump_div (h : Alternates G p) (hp : 0 < p)
    (hx : 0 < x) (hj : LeftJump G x) : LeftJump G (x/p) := by
  obtain ⟨a,ha,hj⟩ := hj
  refine ⟨max 0 (a/p),max_lt (div_pos hx hp) (by gcongr),?_⟩
  intro t ht he
  obtain ⟨ht₀,hat⟩ := max_lt_iff.mp ht.1
  apply hj (p*t) ⟨(div_lt_iff₀' hp).mp hat,(lt_div_iff₀' hp).mp ht.2⟩
  rw [h t ht₀,he,← h _ (div_pos hx hp),mul_div_cancel₀ _ hp.ne']

/-- Remove zero entries without changing a jump sum. -/
theorem LocallyStepped.reduced (h : LocallyStepped G)
    {u v : ℝ} (hu : 0 < u) (huv : u < v) :
    ∃ F : Jumps R, (∀ t ∈ Set.Icc u v, G t = F.step t) ∧
      (∀ x ∈ F.loc, F.weight x ≠ 0) := by
  classical
  obtain ⟨F,hF⟩ := h u v hu huv
  let H : Jumps R := ⟨F.loc.filter (fun x => F.weight x ≠ 0), F.weight,
    fun _ hx => F.nonneg _ (Finset.mem_filter.mp hx).1⟩
  refine ⟨H,?_,fun _ hx => (Finset.mem_filter.mp hx).2⟩
  intro t ht
  rw [hF t ht]
  simp only [H,step,Finset.sum_filter]
  refine Finset.sum_congr rfl ?_
  intro x _
  by_cases hw : F.weight x = 0 <;> simp [hw]

/-- Detection of an actual jump in a compact interval, including its right endpoint. -/
theorem leftJump_iff {u v : ℝ} {F : Jumps R}
    (hF : ∀ t ∈ Set.Icc u v, G t = F.step t)
    (hnz : ∀ y ∈ F.loc, F.weight y ≠ 0)
    (hux : u < x) (hxv : x ≤ v) : LeftJump G x ↔ x ∈ F.loc := by
  let B := insert u (F.loc.filter (· < x))
  have hB : B.Nonempty := ⟨u,Finset.mem_insert_self ..⟩
  let b := B.max' hB
  have hub : u ≤ b := Finset.le_max' _ _ (Finset.mem_insert_self ..)
  have hbx : b < x := by
    have hb : b ∈ B := Finset.max'_mem _ _
    rcases Finset.mem_insert.mp hb with he|he
    · exact he ▸ hux
    · exact (Finset.mem_filter.mp he).2
  have he (t : ℝ) (ht : t ∈ Set.Ioo b x) :
      G x - G t = if x ∈ F.loc then F.weight x else 0 := by
    rw [hF x ⟨hux.le,hxv⟩,hF t ⟨hub.trans ht.1.le,ht.2.le.trans hxv⟩,
      step,step,← Finset.sum_sub_distrib,← Finset.sum_ite_eq' F.loc x F.weight]
    refine Finset.sum_congr rfl ?_
    intro y hy
    rcases lt_trichotomy y x with hyx|rfl|hyx
    · have hyb : y ≤ b := Finset.le_max' _ y
        (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hy,hyx⟩))
      simp [hyx.le,hyx.ne,hyb.trans ht.1.le]
    · simp [ht.2.not_ge]
    · simp [hyx.not_ge,hyx.ne',(ht.2.trans hyx).not_ge]
  constructor
  · rintro ⟨a,ha,hj⟩
    obtain ⟨t,h₁,h₂⟩ := exists_between (max_lt ha hbx)
    obtain ⟨hat,hbt⟩ := max_lt_iff.mp h₁
    by_contra hn
    have hh := he t ⟨hbt,h₂⟩
    rw [ite_eq_right hn] at hh
    exact hj t ⟨hat,h₂⟩ (sub_eq_zero.mp hh).symm
  · intro hx
    refine ⟨b,hbx,?_⟩
    intro t ht htx
    have hh := he t ht
    rw [htx,sub_self,ite_eq_left hx] at hh
    exact hnz x hx hh.symm

/-- Compare the number of pattern jumps with the intrinsic count. Divide the
part past p by p. The resulting two pieces lie on opposite sides of A. -/
theorem period_card {F : Jumps R} {A : ℝ} (ha : Alternates G p) (hp : 5 ≤ p)
    (hA : A ∈ Set.Icc (1:ℝ) 2)
    (hF : ∀ t ∈ Set.Icc (1/2 : ℝ) (2*p), G t = F.step t)
    (hnz : ∀ y ∈ F.loc, F.weight y ≠ 0) :
    (F.fundamental p A).loc.card ≤ periodJumps G p := by
  have hp0 : 0 < p := by linarith
  have ha' : p*A ≤ 2*p := by nlinarith [hA.2]
  have hf : {x ∈ Set.Ico (1:ℝ) p | LeftJump G x}.Finite := by
    refine F.loc.finite_toSet.subset ?_
    intro x hx
    exact (leftJump_iff hF hnz (by linarith [hx.1.1] : 1/2 < x) (by linarith [hx.1.2])).mp hx.2
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn (fun x => if x < p then x else x/p) ?_ ?_ hf
  · intro x hx
    obtain ⟨hx,h₁,h₂⟩ := Finset.mem_filter.mp hx
    have hj := (leftJump_iff hF hnz (by linarith [hA.1] : 1/2 < x) (h₂.le.trans ha')).mpr hx
    by_cases hxp : x < p
    · rw [ite_eq_left hxp]
      exact ⟨⟨hA.1.trans h₁.le,hxp⟩,hj⟩
    · rw [ite_eq_right hxp]
      exact ⟨⟨(le_div_iff₀' hp0).mpr (by linarith),
        ((div_lt_iff₀' hp0).mpr h₂).trans (by linarith [hA.2])⟩,
        ha.jump_div hp0 (by linarith [hA.1]) hj⟩
  · intro x hx y hy he
    obtain ⟨_,hx₁,hx₂⟩ := Finset.mem_filter.mp hx
    obtain ⟨_,hy₁,hy₂⟩ := Finset.mem_filter.mp hy
    have hx' := (div_lt_iff₀' hp0).mpr hx₂
    have hy' := (div_lt_iff₀' hp0).mpr hy₂
    dsimp only at he
    split_ifs at he
    · exact he
    · linarith
    · linarith
    · exact (div_left_inj' hp0.ne').mp he

/-- Recover the actual cutoff, not merely its values almost everywhere. -/
theorem Alternates.model {F : Jumps R} {A δ : ℝ}
    (ha : Alternates G p) (hp : 5 ≤ p)
    (hF : ∀ t ∈ Set.Icc (1/2 : ℝ) (2*p), G t = F.step t)
    (hs : F.Safe p A δ) (hd : 0 < δ) (K : ℕ) :
    ∀ t ≤ 10*p^2, ((F.fundamental p A).truncated p K (F.step A)).step t =
      cutoffStep G p K t := by
  have hp' : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hA := hs.hA
  have hA0 : 0 < A := by linarith [hA.1]
  have ha' : p*A ≤ 2*p := by nlinarith [hA.2]
  intro t ht
  by_cases hct : Jumps.cut p K ≤ t
  · obtain ⟨j,hj,_,htj⟩ := tile_witness hp hA hct ht
    have hθ : 0 < p^j := by positivity
    have hj' : t/(p^j) ∈ Set.Ico A (p*A) := by
      refine ⟨(le_div_iff₀' hθ).mpr htj.1,(div_lt_iff₀' hθ).mpr ?_⟩
      rw [← mul_assoc,← zpow_add_one₀ hp0.ne']
      exact htj.2
    rw [(hs.pattern hp'.le hd).on_tile hp' hA0 hj hct htj,cutoffStep,ite_eq_left hct,
      fundamental_step hj',← hF _ ⟨by linarith [hj'.1,hA.1],hj'.2.le.trans ha'⟩,
      ← ha.zpow hp0 (hA0.trans_le hj'.1),mul_div_cancel₀ _ hθ.ne']
  · rw [truncated_zero _ _ (lt_of_not_ge hct),cutoffStep,ite_eq_right hct]

/-- A true antiperiodic step function supplies finite fundamental data, uniformly
for all values of K and with cardinality bounded by the intrinsic jump count. -/
theorem local_model (hg : LocallyStepped G) (ha : Alternates G p) (hp : 5 ≤ p) :
    ∃ F : Jumps R, ∃ A : ℝ, ∃ v : R, A ∈ Set.Icc (1:ℝ) 2 ∧
      F.Pattern p A v ∧ F.loc.card ≤ periodJumps G p ∧
      ∀ K : ℕ, ∀ t ≤ 10*p^2, (F.truncated p K v).step t = cutoffStep G p K t := by
  obtain ⟨F,hF,hnz⟩ := hg.reduced (by norm_num : (0:ℝ) < 1/2)
    (show (1:ℝ)/2 < 2*p by linarith)
  let E := F.loc ∪ F.loc.image (fun x => x/p)
  have he : E.card ≤ 4*F.loc.card := by
    refine (Finset.card_union_le _ _).trans ?_
    have hi := Finset.card_image_le (f := fun x => x/p) (s := F.loc)
    omega
  obtain ⟨A,hA,hgap⟩ := choose_clear he
  let δ := clearance F.loc.card / 2
  have hd : 0 < δ := half_pos (clearance_pos _)
  have hs : F.Safe p A δ := by
    refine ⟨hA,?_,?_⟩
    · have hh (z : ℝ) (hz : z ∈ E) : A ∉ Set.Icc (z-δ) (z+δ) := by
        intro hz'
        have hgap' : 2*δ ≤ |z-A| := by unfold δ; rw [mul_div_cancel₀ _ (by norm_num)]; exact hgap _ hz
        exact hgap'.not_gt (abs_lt.mpr ⟨by linarith [hz'.2],by linarith [hz'.1]⟩)
      intro x hx
      exact ⟨hh _ (Finset.mem_union_left _ hx),
        hh _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))⟩
    · have hA' : A ∈ Set.Icc (1/2 : ℝ) (2*p) :=
        ⟨by linarith [hA.1],by linarith [hA.2]⟩
      have hpa : p*A ∈ Set.Icc (1/2 : ℝ) (2*p) :=
        ⟨by nlinarith [hA.1],by nlinarith [hA.2]⟩
      rw [← hF _ hA',← hF _ hpa,ha A (by linarith [hA.1])]
  exact ⟨F.fundamental p A,A,F.step A,hA,hs.pattern (by linarith) hd,
    period_card ha hp hA hF hnz,ha.model hp hF hs hd⟩

/-- Section 3 in function notation. The finite weighted representation T of the
cutoff on the observed window may be chosen arbitrarily. -/
def FunctionLocalJumpBound : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ p K : ℕ, p.Prime → 5 ≤ p → 1 ≤ K →
    ∀ G : ℝ → ZMod p, LocallyStepped G → Alternates G p →
    ∀ a : ZMod p, a ≠ 0 → ∀ T : Jumps (ZMod p),
      (∀ t ≤ 10*(p:ℝ)^2, T.step t = cutoffStep G p K t) →
      discrepancy (10*(p:ℝ)^2) (T.conv T) (fun _ => a) ≤ 1/(p:ℝ)^K →
      c*(K:ℝ)^(3/2:ℝ) ≤ (periodJumps G p : ℝ)

theorem local_jump_function (hj : LocalJumpBound) : FunctionLocalJumpBound := by
  obtain ⟨c,hc,hbound⟩ := hj
  refine ⟨c,hc,?_⟩
  intro p K hprime hp _ G hg ha a ha0 T ht hbase
  obtain ⟨F,A,v,hA,hF,hcnt,hmodel⟩ := local_model hg ha (by exact_mod_cast hp)
  let H := F.truncated p K v
  have hsteps (t : ℝ) (h : t ≤ 10*(p:ℝ)^2) : H.step t = T.step t :=
    (hmodel K t h).trans (ht t h).symm
  have hbad : bad (10*(p:ℝ)^2) (H.conv H) (fun _ => a) =
      bad (10*(p:ℝ)^2) (T.conv T) (fun _ => a) := by
    ext t
    by_cases h : t ≤ 10*(p:ℝ)^2
    · simp only [bad, Set.mem_ofPred_eq, square_of_step_eq hsteps h]
    · simp [bad,h]
  have hadm : LocalAdmissible K F.loc.card := by
    refine ⟨p,hprime,hp,F,A,v,a,hA,ha0,rfl,hF,?_⟩
    change discrepancy _ (H.conv H) _ ≤ _
    rw [discrepancy,hbad]
    exact hbase
  exact (hbound _ _ hadm).trans (Nat.cast_le.mpr hcnt)

#print axioms local_model
#print axioms local_jump_function

end DigitChanges
