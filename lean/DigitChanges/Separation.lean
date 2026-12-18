import DigitChanges.SelectionGraph
import DigitChanges.Split

/-! A uniform separation bound for the two residue classes of exponents. -/
noncomputable section
namespace DigitChanges.LocalCount
open Finset

theorem residue_gap {i j r : ℕ} (hr : 30 < r) (hr' : r+30 < period)
    (hi : i % period = 0 ∨ i % period = r)
    (hj : j % period = 0 ∨ j % period = r) (h : i < j) : i+30 ≤ j := by
  have h1 := Nat.mod_add_div i period
  have h2 := Nat.mod_add_div j period
  rcases lt_trichotomy (i/period) (j/period) with h'|h'|h'
  · have hb := Nat.mul_le_mul_left period h'
    rw [Nat.mul_succ] at hb
    omega
  · rw [h'] at h1
    omega
  · have hb := Nat.mul_le_mul_left period h'
    rw [Nat.mul_succ] at hb
    omega

theorem scale_separation {p : ℝ} (hp : 5 ≤ p) {S : Finset ℕ} (hs : S.card ≤ 24)
    {r m : ℕ} (hr : 30 < r) (hr' : r+30 < period)
    (hi : ∀ i ∈ S, (i % period = 0 ∨ i % period = r) ∧ i ≤ m)
    (w : ℕ → ℝ) (hw : ∀ i ∈ S, 1/3 ≤ w i ∧ w i ≤ 3*p)
    (z : ℕ → ℤ) (hz : ∀ i ∈ S, |z i| ≤ 24) (hne : ∃ i ∈ S, z i ≠ 0) :
    1 ≤ 4 * |∑ i ∈ S, (z i:ℝ) * (w i / p^i)| * p^m := by
  let T := S.filter fun i => z i ≠ 0
  have ht : T.Nonempty := by simpa [T,Finset.Nonempty] using hne
  let j := T.min' ht
  have hj : j ∈ T := min'_mem T ht
  obtain ⟨hjs,hzj⟩ := mem_filter.mp hj
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  let f := fun i => (z i:ℝ) * (w i / p^i)
  have htail (i : ℕ) (h : i ∈ T.erase j) : |f i * p^j| ≤ 1/300 := by
    obtain ⟨hne,hti⟩ := mem_erase.mp h
    have his := (mem_filter.mp hti).1
    have hij := (show j ≤ i from min'_le T _ hti).lt_of_ne hne.symm
    have hg := residue_gap hr hr' (hi j hjs).1 (hi i his).1 hij
    have hw' := hw i his
    have hz' : |(z i:ℝ)| ≤ 24 := by exact_mod_cast hz i his
    unfold f
    rw [abs_mul, abs_of_pos (by positivity : 0 < p^j), abs_mul, abs_of_pos
      (div_pos (by linarith : 0 < w i) (by positivity)), ← mul_div_assoc, div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity : 0 < p^i)).mpr
    calc
      _ ≤ 24 * (3*p) * p^j := by gcongr <;> linarith
      _ ≤ (1/300) * (p^j * p * 5^29) := by
        have hn : 0 ≤ p^j * p := by positivity
        linarith
      _ ≤ (1/300) * (p^j * p * p^29) := by gcongr
      _ = (1/300) * p^(j+30) := by rw [← pow_succ, ← pow_add]
      _ ≤ (1/300) * p^i := by gcongr
  have hi' : |∑ i ∈ T.erase j, f i * p^j| ≤ 24 * (1/300:ℝ) := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply (sum_le_sum htail).trans
    rw [sum_const, nsmul_eq_mul]
    have he := ((card_le_card (erase_subset j T)).trans (card_filter_le _ _)).trans hs
    gcongr
    exact_mod_cast he
  have hj' : 1/3 ≤ |f j * p^j| := by
    have hnz : (1:ℝ) ≤ |(z j:ℝ)| := by exact_mod_cast Int.one_le_abs hzj
    have hwj := (hw j hjs).1
    unfold f
    rw [mul_assoc, div_mul_cancel₀ _ (by positivity), abs_mul, abs_of_pos (by linarith : 0 < w j)]
    exact hwj.trans (le_mul_of_one_le_left (by linarith) hnz)
  have he : (∑ i ∈ S, f i) * p^j = f j * p^j + ∑ i ∈ T.erase j, f i * p^j := by
    rw [sum_mul, add_sum_erase T (fun i => f i*p^j) hj]
    symm
    apply sum_subset (filter_subset _ _)
    intro i hi hn
    have : z i = 0 := by simpa [T,hi] using hn
    simp [f,this]
  have hh := abs_sub_le (f j * p^j) ((∑ i ∈ S, f i) * p^j) 0
  have he' : f j * p^j - (∑ i ∈ S, f i) * p^j = -(∑ i ∈ T.erase j, f i * p^j) := by
    rw [he]; ring
  rw [sub_zero, sub_zero, he', abs_neg, abs_mul (∑ i ∈ S, f i), abs_of_pos
    (by positivity : 0 < p^j)] at hh
  change 1 ≤ 4 * |∑ i ∈ S, f i| * p^m
  apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hp1 (hi j hjs).2)
    (by positivity : 0 ≤ 4 * |∑ i ∈ S, f i|))
  linarith only [hh, hi',hj']

def valSum (p : ℝ) (w : ℕ → ℝ) (A : Finset ℕ) := ∑ i ∈ A, w i / p^i
def bit (A : Finset ℕ) (i : ℕ) : ℤ := if i ∈ A then 1 else 0

theorem bit_bound (A : Finset ℕ) (i : ℕ) : 0 ≤ bit A i ∧ bit A i ≤ 1 := by
  unfold bit
  split_ifs <;> simp

theorem bit_sum {A S : Finset ℕ} (p : ℝ) (w : ℕ → ℝ) (h : A ⊆ S) :
    (∑ i ∈ S, (bit A i:ℝ) * (w i / p^i)) = valSum p w A := by
  unfold bit valSum
  simp only [Int.cast_ite, Int.cast_zero, Int.cast_one, ite_mul, one_mul, zero_mul,
    ← sum_filter]
  rw [show S.filter (· ∈ A) = A by ext i; simp only [mem_filter]; exact and_iff_right_of_imp (fun hi => h hi)]

theorem atom_separation {K r : ℕ} {p : ℝ} (hp : 5 ≤ p) (hr : 30 < r)
    (hr' : r+30 < period) (w : ℕ → ℝ) (hw : ∀ i, 1/3 ≤ w i ∧ w i ≤ 3*p)
    (A B : Finset (Atom K r)) (ha : A.card ≤ 4) (hb : B.card ≤ 4) (hne : A ≠ B) :
    1 ≤ 4 * |(∑ i ∈ A, w i.1.val / p^i.1.val) - ∑ i ∈ B, w i.1.val / p^i.1.val| *
      p^(2*(K/1000)+4) := by
  let e : Atom K r → ℕ := fun i => i.1.val
  have he : Function.Injective e := fun _ _ h => Subtype.ext (Fin.ext h)
  let a := A.image e
  let b := B.image e
  let S := a ∪ b
  have ha' := (show a.card ≤ 4 from card_image_le.trans ha)
  have hb' := (show b.card ≤ 4 from card_image_le.trans hb)
  have hc : S.card ≤ 24 := (card_union_le a b).trans (by omega)
  have hi : ∀ i ∈ S, (i % period = 0 ∨ i % period = r) ∧ i ≤ 2*(K/1000)+4 := by
    intro i h
    have ht : i ∈ (A ∪ B).image e := by rw [image_union]; exact h
    obtain ⟨j,_,rfl⟩ := mem_image.mp ht
    exact ⟨j.property.imp_left And.right, Nat.le_of_lt_succ j.1.isLt⟩
  let z := fun i => bit a i - bit b i
  have hz : ∀ i ∈ S, |z i| ≤ 24 := by
    intro i _
    have := bit_bound a i
    have := bit_bound b i
    unfold z
    rw [abs_le]
    omega
  have hn : ∃ i ∈ S, z i ≠ 0 := by
    by_contra! h
    apply hne
    apply Finset.image_injective he
    change a = b
    ext i
    by_cases h1 : i ∈ a <;> by_cases h2 : i ∈ b
    · simp [h1,h2]
    · have hi' := h i (mem_union_left _ h1)
      simp [z,bit,h1,h2] at hi'
    · have hi' := h i (mem_union_right _ h2)
      simp [z,bit,h1,h2] at hi'
    · simp [h1,h2]
  have h := scale_separation hp hc hr hr' hi w (fun i _ => hw i) z hz hn
  simp only [z, Int.cast_sub, sub_mul, sum_sub_distrib,
    bit_sum p w (show a ⊆ S from subset_union_left),
    bit_sum p w (show b ⊆ S from subset_union_right)] at h
  unfold valSum a b at h
  rw [sum_image he.injOn, sum_image he.injOn] at h
  exact h

def BoundedSet (r m : ℕ) (A : Finset ℕ) :=
  A.card ≤ 4 ∧ ∀ i ∈ A, (i % period = 0 ∨ i % period = r) ∧ i ≤ m

theorem six_cancel {r m : ℕ} {p : ℝ} (hp : 5 ≤ p) (hr : 30 < r)
    (hr' : r+30 < period) (w : ℕ → ℝ) (hw : ∀ i, 1/3 ≤ w i ∧ w i ≤ 3*p)
    {a b c d e f : Finset ℕ} (ha : BoundedSet r m a) (hb : BoundedSet r m b)
    (hc : BoundedSet r m c) (hd : BoundedSet r m d) (he : BoundedSet r m e)
    (hf : BoundedSet r m f)
    (ht : 4 * |valSum p w a + valSum p w b + valSum p w c -
           valSum p w d - valSum p w e - valSum p w f| * p^m < 1) (i : ℕ) :
    bit a i + bit b i + bit c i - bit d i - bit e i - bit f i = 0 := by
  let S := a ∪ b ∪ c ∪ d ∪ e ∪ f
  have hs : S.card ≤ 24 := by
    unfold S
    exact (card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add ha.1 hb.1)) hc.1)) hd.1)) he.1)) hf.1)
  have hi : ∀ j ∈ S, (j % period = 0 ∨ j % period = r) ∧ j ≤ m := by
    intro j hj
    simp only [S, mem_union] at hj
    rcases hj with (((((h|h)|h)|h)|h)|h)
    · exact ha.2 _ h
    · exact hb.2 _ h
    · exact hc.2 _ h
    · exact hd.2 _ h
    · exact he.2 _ h
    · exact hf.2 _ h
  let z := fun j => bit a j + bit b j + bit c j - bit d j - bit e j - bit f j
  have hz : ∀ j ∈ S, |z j| ≤ 24 := by
    intro j _
    have := bit_bound a j
    have := bit_bound b j
    have := bit_bound c j
    have := bit_bound d j
    have := bit_bound e j
    have := bit_bound f j
    unfold z
    rw [abs_le]
    omega
  by_cases hj : i ∈ S
  · by_contra hne
    have h := scale_separation hp hs hr hr' hi w (fun j _ => hw j) z hz ⟨i,hj,hne⟩
    simp only [z, Int.cast_add, Int.cast_sub, sub_mul, add_mul, sum_sub_distrib,
      sum_add_distrib] at h
    rw [bit_sum p w (show a ⊆ S by unfold S; grind),
        bit_sum p w (show b ⊆ S by unfold S; grind),
        bit_sum p w (show c ⊆ S by unfold S; grind),
        bit_sum p w (show d ⊆ S by unfold S; grind),
        bit_sum p w (show e ⊆ S by unfold S; grind),
        bit_sum p w (show f ⊆ S by unfold S; grind)] at h
    exact ht.not_ge h
  · simp only [S, mem_union, not_or] at hj
    simp [bit,hj]
end DigitChanges.LocalCount
