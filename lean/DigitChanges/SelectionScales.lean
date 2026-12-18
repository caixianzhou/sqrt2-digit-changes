import Mathlib

/-! The representation counting and exponent selection in Section 4.
    All constants are integers, independent of the prime and induction constant.
    Here A, B are upper bounds on the ratios m/b₁ and m/b₂. -/

namespace DigitChanges.LocalCount
open Finset
open scoped Classical
noncomputable section

def A : ℕ := 3000 ^ 2
def L : ℕ := 1000 * A
def B : ℕ := (3 * L) ^ 2
def C : ℕ := 720 * A * B
def period : ℕ := 500 * C
def G : ℕ := 4000 * period ^ 2 * C

theorem Cpos : 0 < C := by decide
theorem Lpos : 0 < L := by decide
theorem period_pos : 0 < period := by decide
theorem Gpos : 0 < G := by decide

/-- Record a representative x, a scale r, and an active cluster label. -/
abbrev Triple (b₂ : ℕ) := (ℝ × ℕ) × Fin b₂

/-- Each chosen additional representation has a pair (s,v) and an exponent q.
The hypotheses are the separated representatives and the conclusions of the
additional-representation lemma, with p^(-q) v written as the small summand.
The shift r is recorded with its reciprocal power. -/
structure Samples (K m b₁ b₂ : ℕ) where
  p : ℝ
  hp : 5 ≤ p
  good : Finset (ℝ × ℕ)
  enough : b₁ * (Icc ((K+7)/8) (K/4)).card ≤ good.card + 44 * m * (K / L)
  separated : ∀ a ∈ good, ∀ b ∈ good, a.1 ≠ b.1 → 1 / p^(K/1000) < |a.1 - b.1|
  pairs : Finset (ℝ × ℝ)
  size : pairs.card ≤ 4 * m^2
  pair : Triple b₂ → ℝ × ℝ
  q : Triple b₂ → ℤ
  mem : ∀ a : Triple b₂, a.1 ∈ good → pair a ∈ pairs
  v : ∀ a : Triple b₂, a.1 ∈ good → 1 ≤ (pair a).2 ∧ (pair a).2 ≤ 2*p
  small : ∀ a : Triple b₂, a.1 ∈ good → p^(-q a) * (pair a).2 ≤ 4*p
  near : ∀ a : Triple b₂, a.1 ∈ good →
    |(pair a).1 + p^(-q a) * (pair a).2 - a.1.1| < 1 / p^(K/1000) / 2
  scale : ∀ a : Triple b₂, a.1 ∈ good →
    let d := (pair a).1 + p^(-q a) * (pair a).2 - a.1.1
    1/2 ≤ d * p^a.1.2 ∧ d * p^a.1.2 ≤ 3*p
  gap : ∀ a : Triple b₂, a.1 ∈ good →
    let t := p^(-q a) * (pair a).2
    0 < a.1.1 - (pair a).1 ∧ a.1.1 - (pair a).1 ≤ t ∧ t ≤ 2*(a.1.1 - (pair a).1)
  disjoint : ∀ a b : Triple b₂, a.1 ∈ good → a.1 = b.1 →
    (pair a).1 + p^(-q a) * (pair a).2 = (pair b).1 + p^(-q b) * (pair b).2 → a.2 = b.2

namespace Samples
variable {K m b₁ b₂ : ℕ} (S : Samples K m b₁ b₂)

def all := S.good ×ˢ (univ : Finset (Fin b₂))

def shifts (z : ℝ × ℝ) : Finset ℤ :=
  (S.all.filter (fun a => S.pair a = z)).image S.q

def selected (z : ℝ × ℝ) : Finset ℕ :=
  ((S.shifts z).filter (fun q => 10 ≤ q ∧ q ≤ (K / 1000 : ℕ) + (4 : ℤ))).image Int.toNat

theorem selected_mem {z : ℝ × ℝ} {n : ℕ} (hn : n ∈ S.selected z) :
    10 ≤ n ∧ n ≤ K / 1000 + 4 ∧ ∃ a ∈ S.all, S.pair a = z ∧ S.q a = n := by
  obtain ⟨q, hq, rfl⟩ := mem_image.mp hn
  obtain ⟨hs, hlo, hhi⟩ := mem_filter.mp hq
  obtain ⟨a, ha, he⟩ := mem_image.mp hs
  exact ⟨by omega, by omega, a, (mem_filter.mp ha).1, (mem_filter.mp ha).2, by omega⟩

private theorem q_low {a : Triple b₂} (ha : a.1 ∈ S.good) : -1 ≤ S.q a := by
  have hp := S.hp
  by_contra! h
  have he : S.p^2 ≤ S.p^(-S.q a) := by
    rw [← zpow_natCast]
    exact zpow_le_zpow_right₀ (by linarith) (by omega)
  have hh : S.p^2 ≤ 4*S.p :=
    (le_trans he (le_mul_of_one_le_right (by positivity) (S.v a ha).1)).trans (S.small a ha)
  nlinarith

private theorem q_high {a : Triple b₂} (ha : a.1 ∈ S.good)
    (hq : (K / 1000 : ℕ) + (4 : ℤ) < S.q a) :
    a.1.1 - (S.pair a).1 < 1 / S.p^(K/1000) := by
  have hp := S.hp
  have he : S.p^(K/1000+2) ≤ S.p^(S.q a) := by
    rw [← zpow_natCast]
    exact zpow_le_zpow_right₀ (by linarith) (by omega)
  refine (S.gap a ha).2.1.trans_lt ?_
  rw [zpow_neg, inv_mul_eq_div]
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  rw [one_mul]
  apply lt_of_lt_of_le _ he
  rw [pow_add, mul_comm (S.p^(K/1000))]
  exact mul_lt_mul_of_pos_right (by nlinarith [(S.v a ha).2]) (by positivity)

private theorem high_order {a b : Triple b₂} (ha : a.1 ∈ S.good) (hb : b.1 ∈ S.good)
    (he : S.pair a = S.pair b) (hx : a.1.1 = b.1.1) : S.q a ≤ S.q b := by
  have hp := S.hp
  by_contra! h
  have hh : S.p * (S.p^(-S.q a) * (S.pair a).2) ≤ S.p^(-S.q b) * (S.pair a).2 := by
    rw [← mul_assoc]
    nth_rw 1 [← zpow_one S.p]
    rw [← zpow_add₀ (by linarith : S.p ≠ 0)]
    exact mul_le_mul_of_nonneg_right
      (zpow_le_zpow_right₀ (by linarith) (by omega)) (by linarith [(S.v a ha).1])
  have ga := S.gap a ha
  rw [he] at hh
  rw [he, hx] at ga
  have gg := mul_le_mul_of_nonneg_left ga.2.1 (by linarith : 0 ≤ S.p)
  nlinarith only [gg, hh, (S.gap b hb).2.2, mul_pos (show 0 < S.p-2 by linarith) ga.1]

private theorem q_high_unique {a b : Triple b₂} (ha : a.1 ∈ S.good) (hb : b.1 ∈ S.good)
    (he : S.pair a = S.pair b) (hqa : (K / 1000 : ℕ) + (4 : ℤ) < S.q a)
    (hqb : (K / 1000 : ℕ) + (4 : ℤ) < S.q b) : S.q a = S.q b := by
  have hx : a.1.1 = b.1.1 := by
    by_contra hn
    have ha' := S.q_high ha hqa
    have hag := (S.gap a ha).1
    rw [he] at ha' hag
    apply (S.separated _ ha _ hb hn).not_ge
    exact abs_le.mpr ⟨by linarith [S.q_high hb hqb], by linarith [(S.gap b hb).1]⟩
  exact le_antisymm (S.high_order ha hb he hx) (S.high_order hb ha he.symm hx.symm)

private theorem r_order {d : ℝ} {r t : ℕ}
    (hr : d*S.p^r ≤ 3*S.p) (ht : 1/2 ≤ d*S.p^t) : r < t+5 := by
  have hp := S.hp
  have hd : 0 ≤ d := by
    by_contra! h
    linarith [mul_neg_of_neg_of_pos h (by positivity : 0 < S.p^t)]
  by_contra! h
  have hh := (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by linarith : 1 ≤ S.p) (show t + 3 ≤ r by omega)) hd).trans hr
  rw [pow_add, ← mul_assoc] at hh
  have h₃ : 6*S.p < S.p^3 := by
    rw [pow_succ, mul_comm 6, mul_comm (S.p^2)]
    exact mul_lt_mul_of_pos_left (by nlinarith) (by linarith)
  linarith [mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ S.p^3)]

private theorem repeat_inj {a b : Triple b₂} (ha : a.1 ∈ S.good) (hb : b.1 ∈ S.good)
    (he : S.pair a = S.pair b) (hq : S.q a = S.q b) (hr : a.1.2 % 5 = b.1.2 % 5) :
    a = b := by
  have hx : a.1.1 = b.1.1 := by
    by_contra hn
    have ha' := abs_lt.mp (S.near a ha)
    have hb' := abs_lt.mp (S.near b hb)
    rw [he,hq] at ha'
    apply (S.separated _ ha _ hb hn).not_ge
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hs := S.scale a ha
  rw [he,hq,hx] at hs
  have ht := S.scale b hb
  have h₁ := S.r_order hs.2 ht.1
  have h₂ := S.r_order ht.2 hs.1
  have hf := Prod.ext hx (show a.1.2 = b.1.2 by omega)
  exact Prod.ext hf (S.disjoint _ _ ha hf (by rw [he,hq]))

/-- Each pair (s,v) and exponent q accounts for at most five triples. -/
theorem multiplicity (z : ℝ × ℝ) (q : ℤ) :
    ((S.all.filter (fun a => S.pair a = z)).filter (fun a => S.q a = q)).card ≤ 5 := by
  rw [← card_range 5]
  refine card_le_card_of_injOn (fun a => a.1.2 % 5) (fun _ _ => mem_range.mpr (Nat.mod_lt _ (by decide : 0 < 5))) ?_
  intro a ha b hb h
  obtain ⟨ha, hqa⟩ := mem_filter.mp ha
  obtain ⟨hb, hqb⟩ := mem_filter.mp hb
  obtain ⟨ha, hpa⟩ := mem_filter.mp ha
  obtain ⟨hb, hpb⟩ := mem_filter.mp hb
  exact S.repeat_inj (mem_product.mp ha).1 (mem_product.mp hb).1
    (hpa.trans hpb.symm) (hqa.trans hqb.symm) h

/-- At most eleven small and one large exponent per pair are discarded. -/
theorem shifts_bound (z : ℝ × ℝ) : (S.shifts z).card ≤ (S.selected z).card + 12 := by
  let Q := S.shifts z
  let mid := Q.filter (fun q => 10 ≤ q ∧ q ≤ (K / 1000 : ℕ) + (4 : ℤ))
  let tooBig := Q.filter (fun q => (K / 1000 : ℕ) + (4 : ℤ) < q)
  have hu : tooBig.card ≤ 1 := by
    rw [card_le_one]
    intro q hq q' hq'
    obtain ⟨h,qb⟩ := mem_filter.mp hq
    obtain ⟨h',qb'⟩ := mem_filter.mp hq'
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    obtain ⟨b,hb,rfl⟩ := mem_image.mp h'
    obtain ⟨ha,ea⟩ := mem_filter.mp ha
    obtain ⟨hb,eb⟩ := mem_filter.mp hb
    exact S.q_high_unique (mem_product.mp ha).1 (mem_product.mp hb).1
      (ea.trans eb.symm) qb qb'
  have hs : Q ⊆ mid ∪ (Icc (-1) 9 ∪ tooBig) := by
    intro q hq
    by_cases h : (K / 1000 : ℕ) + (4 : ℤ) < q
    · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hq,h⟩))
    by_cases h' : 10 ≤ q
    · exact mem_union_left _ (mem_filter.mpr ⟨hq,h',not_lt.mp h⟩)
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hq
    exact mem_union_right _ (mem_union_left _ (mem_Icc.mpr
      ⟨S.q_low (mem_product.mp (mem_filter.mp ha).1).1, by omega⟩))
  have hi : Set.InjOn Int.toNat (mid : Set ℤ) := by
    intro a ha b hb he
    have := (mem_filter.mp ha).2.1
    have := (mem_filter.mp hb).2.1
    omega
  have hc : mid.card = (S.selected z).card := (card_image_iff.mpr hi).symm
  have hb := (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add le_rfl (card_union_le _ _)))
  rw [hc, Int.card_Icc] at hb
  change Q.card ≤ _
  omega

theorem good_count (hK : 72 ≤ K) (ha : m ≤ A*b₁) : K*b₁ ≤ 18*S.good.card := by
  have h₁ : K ≤ 9 * (Icc ((K+7)/8) (K/4)).card := by rw [Nat.card_Icc]; omega
  have h₂ : 900*m*(K/L) ≤ K*b₁ := by
    calc
      _ ≤ 1000*(A*b₁)*(K/L) := by gcongr; norm_num
      _ = L*(K/L)*b₁ := by unfold L; ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_div_le _ _)
  nlinarith only [Nat.mul_le_mul_right b₁ h₁, h₂, S.enough, Nat.zero_le (m * (K / L))]

theorem many_shifts (hK : 8640*A*B ≤ K) (hm : 0 < m) (ha : m ≤ A*b₁) (hb : m ≤ B*b₂) :
    ∃ z ∈ S.pairs, K ≤ C * (S.selected z).card := by
  have hc := S.good_count (le_trans (by decide) hK) ha
  have hK' : 0 < K := lt_of_lt_of_le (by decide) hK
  have hs : K*m^2 ≤ 18*A*B*S.all.card := by
    have he : S.all.card = S.good.card * b₂ := by simp [all]
    rw [he]
    calc
      _ ≤ K*((A*b₁)*(B*b₂)) := by rw [pow_two]; gcongr
      _ = A*B*b₂*(K*b₁) := by ring
      _ ≤ A*B*b₂*(18*S.good.card) := by gcongr
      _ = _ := by ring
  have hne : S.pairs.Nonempty := by
    have ht : 0 < 18*A*B*S.all.card := lt_of_lt_of_le (by positivity) hs
    obtain ⟨a, ha⟩ := card_pos.mp (Nat.pos_of_mul_pos_left ht)
    exact ⟨_, S.mem a (mem_product.mp ha).1⟩
  obtain ⟨z,hz,hmax⟩ := S.pairs.exists_max_image (fun z => (S.selected z).card) hne
  have ht : S.all.card ≤ (5*((S.selected z).card+12)) * S.pairs.card := by
    apply card_le_mul_card_image_of_maps_to (f := S.pair)
      (fun a ha => S.mem a (mem_product.mp ha).1)
    intro y hy
    refine (card_le_mul_card_image_of_maps_to (f := S.q) (t := S.shifts y)
      (fun _ h => mem_image_of_mem _ h) 5 (fun q _ => S.multiplicity y q)).trans ?_
    exact Nat.mul_le_mul_left 5 ((S.shifts_bound y).trans (Nat.add_le_add_right (hmax y hy) 12))
  have hd : K ≤ 360*A*B*((S.selected z).card+12) := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < m^2 by positivity)
    refine hs.trans ?_
    refine (Nat.mul_le_mul_left _ (ht.trans (Nat.mul_le_mul_left _ S.size))).trans ?_
    exact le_of_eq (by ring)
  refine ⟨z,hz,?_⟩
  unfold C
  nlinarith only [hK,hd]

end Samples

def residue (Q : Finset ℕ) (r : ℕ) := Q.filter fun q => q % period = r

/-- The cyclic boundary removes at most 61 residue classes. -/
theorem separated_residue {K : ℕ} (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q ≤ K)
    (hK : period ≤ K) (large : K ≤ C * Q.card) :
    ∃ r : ℕ, 30 < r ∧ r + 30 < period ∧ K ≤ 2*C*period*(residue Q r).card := by
  let middle := Ico 31 (period - 30)
  let boundary := range 31 ∪ Ico (period - 30) period
  let inside := Q.filter (fun q => q % period ∈ middle)
  let outside := Q.filter (fun q => q % period ∉ middle)
  have hmid : middle.Nonempty := by
    exact ⟨31,mem_Ico.mpr ⟨le_rfl, by decide⟩⟩
  have hbd : boundary.card ≤ 61 := by
    refine (card_union_le _ _).trans ?_
    rw [card_range, Nat.card_Ico]
    omega
  have hout : outside.card ≤ (K/period+1)*61 := by
    refine (card_le_mul_card_image_of_maps_to (s := outside) (t := boundary)
      (f := fun q => q % period) ?_ (K/period+1) ?_).trans (Nat.mul_le_mul_left _ hbd)
    · intro q hq
      have hh := (mem_filter.mp hq).2
      have hr := Nat.mod_lt q period_pos
      simp only [middle,mem_Ico] at hh
      simp only [boundary,mem_union,mem_range,mem_Ico]
      omega
    · intro r _
      rw [← card_range (K/period+1)]
      refine card_le_card_of_injOn (fun q => q/period) ?_ ?_
      · intro q hq
        exact mem_range.mpr (Nat.lt_succ_of_le
          (Nat.div_le_div_right (hQ q (mem_filter.mp (mem_filter.mp hq).1).1)))
      · intro q hq t ht he
        have heq : q % period = t % period :=
          (mem_filter.mp hq).2.trans (mem_filter.mp ht).2.symm
        exact (Nat.mod_add_div q period).symm.trans
          ((congrArg₂ (· + ·) heq (congrArg (period * ·) he)).trans (Nat.mod_add_div t period))
  have hminor : 2*C*outside.card ≤ K := by
    calc
      _ ≤ 2*C*((K/period+1)*61) := by gcongr
      _ ≤ period * (K/period+1) / 2 := by
        apply Nat.le_div_iff_mul_le (by decide : 0 < 2) |>.mpr
        rw [show period = 500*C from rfl] at *
        nlinarith only [Nat.zero_le (C * (K/(500*C)+1))]
      _ ≤ K := by
        rw [mul_add, mul_one]
        have := Nat.mul_div_le K period
        omega
  obtain ⟨r, hr, hrmax⟩ := middle.exists_max_image (fun r => (residue Q r).card) hmid
  have hinside : inside.card ≤ (residue Q r).card * period := by
    have hmc : middle.card ≤ period := by unfold middle; rw [Nat.card_Ico]; omega
    refine (card_le_mul_card_image_of_maps_to (s := inside) (t := middle)
      (f := fun q => q%period) (fun _ h => (mem_filter.mp h).2) (residue Q r).card ?_).trans
      (Nat.mul_le_mul_left _ hmc)
    intro t ht
    refine (card_le_card ?_).trans (hrmax t ht)
    intro q hq
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hq).1).1,(mem_filter.mp hq).2⟩
  obtain ⟨hlo,hhi⟩ := mem_Ico.mp hr
  refine ⟨r,hlo,by omega,?_⟩
  have hsum : inside.card + outside.card = Q.card :=
    card_filter_add_card_filter_not (s := Q) (fun q => q % period ∈ middle)
  rw [← hsum] at large
  nlinarith only [large,hminor,Nat.mul_le_mul_left C hinside]

#print axioms Samples.many_shifts
#print axioms separated_residue

end
end DigitChanges.LocalCount
