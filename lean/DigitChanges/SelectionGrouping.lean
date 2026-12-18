import DigitChanges.SelectionExceptions
import DigitChanges.LocalTruncate

/-! Extract an entire long group from any surviving ordered representation.
The exponent stored for a point p^j x is 5-j. It is nonnegative throughout
the observed tiles, and differences of stored exponents are true shifts. -/

namespace DigitChanges.LocalCount
open Finset Jumps
open scoped Classical
noncomputable section

variable {K r : ℕ} {p A : ℝ} {R : Type*} [CommRing R] {F : Jumps R} {v : R}

theorem jump_index (h : F.Pattern p A v) (hp : 5 ≤ p) (hA : A ∈ Set.Icc (1:ℝ) 2)
    (hK : 10000 ≤ K) {x : ℝ} (hx : x ∈ (F.truncated p K v).loc)
    (hl : 1/p^(K/250)/2 < x) :
    ∃ a ∈ F.loc, ∃ i : ℕ, i ≤ K/200+5 ∧ x = p^5*a/p^i := by
  have hp0 : 0 < p := by linarith
  have hcut : cut p K < x := by
    apply lt_of_le_of_lt _ hl
    rw [cut,div_div]
    exact (one_div_le_one_div_of_le (by positivity) (by
      calc
        _ ≤ p^(K/250)*p := by gcongr; linarith
        _ = p^(K/250+1) := (pow_succ _ _).symm
        _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)))
  obtain ⟨o,ho,he⟩ := mem_image.mp (mem_collect.mp hx).1
  rcases o with _ | ⟨j,a⟩
  · exact (hcut.ne he).elim
  change max (cut p K) (p^j*a) = x at he
  have hx' : p^j*a = x := by
    rw [max_eq_right (by by_contra! hn; rw [max_eq_left hn.le] at he; exact hcut.ne he)] at he
    exact he
  obtain ⟨hj,ha⟩ := mem_product.mp (some_mem_insertNone.mp ho)
  have hj' := (mem_Ico.mp hj).2
  let i := (5-j).toNat
  have hi : j + (i:ℤ) = 5 := by unfold i; omega
  have heq : x = p^5*a/p^i := by
    rw [eq_div_iff (by positivity),← hx',mul_right_comm,← zpow_natCast p i,
      ← zpow_add₀ hp0.ne',hi]
    norm_num
  refine ⟨a,ha,i,?_,heq⟩
  by_contra! hh
  have hpow : p^5*(2*p)*(p^(K/250)*2) ≤ p^i := by
    calc
      _ = p^(K/250+6)*4 := by rw [pow_add]; ring
      _ ≤ p^(K/250+6)*p := by gcongr; linarith
      _ = p^(K/250+7) := (pow_succ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)
  rw [heq,div_div] at hl
  have ha' : a ≤ 2*p := (h.interior a ha).2.le.trans (by nlinarith [hA.2])
  apply hl.not_ge
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha' (by positivity))
    (by positivity)).trans hpow


variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A whole group retained before the short-group deletion. -/
structure LongGroup (K : ℕ) (σ : Finset V → ℝ) (p η x y : ℝ) (T : Finset V) where
  I : Finset ℕ
  d : ℕ
  size : 40 ≤ I.card
  zero : 0 ∈ I
  last : d ∈ I
  hd : 0 < d
  bound : d ≤ K/200+5
  shifts : ∀ u ∈ I, period ∣ u ∧ u ≤ d
  S : ℕ → Finset V
  t : ℝ
  four : ∀ u ∈ I, (S u).card = 4
  approx : ∀ u ∈ I, |x+t/p^u-σ (S u)| ≤ 10*η
  current : ∃ u ∈ I, S u = T ∧ t/p^u = y

theorem long_of_index {F₀ : Finset ℝ} {σ : Finset V → ℝ} {η : ℝ}
    {g : Label} {j : ℕ} {T : Finset V} (hg : g ∈ groups K F₀)
    (hj : j ∈ indices K σ p η g) (ht : T ∈ patches σ p η g j)
    (hs : T ∉ D₁ K F₀ σ p η)
    (sep : ∀ S T, S.card = 4 → T.card = 4 → S ≠ T → 20*η < |σ S-σ T|) :
    Nonempty (LongGroup K σ p η (firstPoint p g) (secondPoint p g j) T) := by
  let J := indices K σ p η g
  have hcard : 40 ≤ J.card := by
    by_contra! hh
    exact hs (mem_biUnion.mpr ⟨g,mem_filter.mpr ⟨hg,hh⟩,mem_biUnion.mpr ⟨j,hj,ht⟩⟩)
  let j₀ := J.min' ⟨j,hj⟩
  have hzero : j₀ ∈ J := min'_mem J _
  have hmin : ∀ u ∈ J, j₀ ≤ u := fun u hu => min'_le J u hu
  let I := J.image (· - j₀)
  have h0 : 0 ∈ I := mem_image.mpr ⟨j₀,hzero,Nat.sub_self _⟩
  have hI : 40 ≤ I.card := by
    have hinj : Set.InjOn (· - j₀) (J : Set ℕ) := by
      intro u hu v hv he
      have := hmin u hu
      have := hmin v hv
      change u-j₀ = v-j₀ at he
      omega
    exact hcard.trans (card_image_iff.mpr hinj).ge
  let d := I.max' ⟨0,h0⟩
  have hd : d ∈ I := max'_mem I _
  have hmax : ∀ u ∈ I, u ≤ d := fun u hu => le_max' I u hu
  have hpos : 0 < d := by
    by_contra! hh
    have hsub : I ⊆ {0} := by
      intro u hu
      rw [mem_singleton]
      have := hmax u hu
      omega
    have := card_le_card hsub
    rw [card_singleton] at this
    omega
  have hJ : ∀ u ∈ I, j₀+u ∈ J := by
    intro u hu
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
    rwa [Nat.add_sub_of_le (hmin a ha)]
  have hbound : d ≤ K/200+5 := by
    have := mem_range.mp (mem_filter.mp (hJ d hd)).1
    omega
  have hex : ∀ u ∈ I, ∃ S, S ∈ patches σ p η g (j₀+u) :=
    fun u hu => (mem_filter.mp (hJ u hu)).2.2
  choose! S hS using hex
  have he : ∀ u, secondPoint p g j₀ / p^u = secondPoint p g (j₀+u) := by
    intro u
    unfold secondPoint
    rw [div_div,pow_add]
  refine ⟨⟨I,d,hI,h0,hd,hpos,hbound,?_,S,secondPoint p g j₀,?_,?_,?_⟩⟩
  · intro u hu
    have hh : j₀ ≡ j₀+u [MOD period] :=
      (mem_filter.mp hzero).2.1.trans (mem_filter.mp (hJ u hu)).2.1.symm
    have hv := (Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mp hh
    exact ⟨by simpa using hv,hmax u hu⟩
  · intro u hu
    exact (mem_patches.mp (hS u hu)).1
  · intro u hu
    rw [he]
    exact (mem_patches.mp (hS u hu)).2
  · have hh : j-j₀ ∈ I := mem_image_of_mem _ hj
    have hcurr := hS _ hh
    rw [Nat.add_sub_of_le (hmin j hj)] at hcurr
    exact ⟨_,hh,card_le_one.mp (patches_card sep p g j) _ hcurr _ ht,
      by rw [he,Nat.add_sub_of_le (hmin j hj)]⟩

/-- A representation surviving D₀ and D₁ belongs to a full long group.
Its two summands are both separated from zero. -/
theorem group_of_representation (h : F.Pattern p A v) (hp : 5 ≤ p)
    (hA : A ∈ Set.Icc (1:ℝ) 2) (hK : 10000 ≤ K)
    {σ : Finset V → ℝ} {η : ℝ} {T : Finset V}
    (hη : 100*η ≤ 1/p^(K/250)) (hc : T.card = 4)
    (h₀ : T ∉ D₀ (F.truncated p K v).loc σ (1/p^(K/250)) η)
    (h₁ : T ∉ D₁ K F.loc σ p η)
    (sep : ∀ S T, S.card = 4 → T.card = 4 → S ≠ T → 20*η < |σ S-σ T|)
    {x y : ℝ} (hx : x ∈ (F.truncated p K v).loc) (hy : y ∈ (F.truncated p K v).loc)
    (hyx : y ≤ x) (hsum : |x+y-σ T| ≤ 10*η) :
    35*η < y ∧ Nonempty (LongGroup K σ p η x y T) := by
  have hv := (D₀_avoid h₀ hc hx).1
  have hl : 1/p^(K/250)/2 < y := by
    have he : |x-σ T| ≤ 10*η+y := by
      rw [show x-σ T = (x+y-σ T) - y by ring]
      have hy0 := (F.truncated p K v).nonneg y hy
      exact (abs_sub _ _).trans (add_le_add hsum (abs_of_nonneg hy0).le)
    linarith [abs_nonneg (x+y-σ T)]
  refine ⟨by linarith [abs_nonneg (x+y-σ T)],?_⟩
  obtain ⟨a,ha,i,hi,he⟩ := jump_index h hp hA hK hx (hl.trans_le hyx)
  obtain ⟨b,hb,j,hj,hf⟩ := jump_index h hp hA hK hy hl
  let g : Label := (a,b,i,j % period)
  have hg : g ∈ groups K F.loc :=
    mem_product.mpr ⟨ha,mem_product.mpr ⟨hb,mem_product.mpr
      ⟨mem_range.mpr (show i < K/200+6 by omega),mem_range.mpr (Nat.mod_lt j period_pos)⟩⟩⟩
  change x = firstPoint p g at he
  change y = secondPoint p g j at hf
  rw [he,hf] at hsum ⊢
  have ht : T ∈ patches σ p η g j := mem_patches.mpr ⟨hc,hsum⟩
  exact long_of_index hg (mem_filter.mpr ⟨mem_range.mpr (by omega),rfl,⟨T,ht⟩⟩) ht h₁ sep

#print axioms jump_index
#print axioms long_of_index
#print axioms group_of_representation

end
end DigitChanges.LocalCount
