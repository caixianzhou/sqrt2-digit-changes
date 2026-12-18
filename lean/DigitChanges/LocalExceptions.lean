import DigitChanges.LocalRep
import DigitChanges.LocalTruncate

/-! The count of discarded representative/scale pairs in the extra representation lemma. -/

noncomputable section
namespace DigitChanges.Jumps

def scales (K : ℕ) := Finset.Icc ((K+7)/8) (K/4)

theorem scale_small {K k r : ℕ} {p : ℝ} (hp : 5 ≤ p) (hK : 200 ≤ K)
    (hk : 16*k ≤ K) (hr : r ∈ scales K) :
    40*p*(1/p^r) < 1/p^k := by
  have hp0 : 0 < p := by linarith
  have hrl := (Finset.mem_Icc.mp hr).1
  have hpow : 40*p*p^k < p^r := by
    calc
      _ < p^4*p^k := by
        apply mul_lt_mul_of_pos_right _ (by positivity)
        calc
          40*p < p^3 * p := mul_lt_mul_of_pos_right
            (lt_of_lt_of_le (by norm_num : (40 : ℝ) < 5^3) (by gcongr)) hp0
          _ = p^4 := by ring
      _ = p^(4+k) := (pow_add p 4 k).symm
      _ ≤ p^r := pow_le_pow_right₀ (by linarith) (by omega)
  field_simp
  linarith

def obstructs (p : ℝ) (k : ℕ) (z : ℝ) (a : ℝ × ℕ) : Prop :=
  (1/p^a.2)*(1/p^k)/20 ≤ |z-a.1| ∧ |z-a.1| ≤ 20*p*(1/p^a.2)

theorem obstructs_span {k : ℕ} {p z : ℝ} (hp : 5 ≤ p)
    {a b : ℝ × ℕ} (ha : obstructs p k z a) (hb : obstructs p k z b)
    (he : a.1 = b.1) : b.2 < a.2 + k + 6 := by
  have hp0 : 0 < p := by linarith
  have h := ha.1
  rw [he] at h
  have hh := h.trans hb.2
  field_simp at hh
  by_contra! hn
  have hp5 : 400 < p^5 := lt_of_lt_of_le (by norm_num : (400 : ℝ) < 5^5) (by gcongr)
  have ht : 400*p*p^a.2*p^k < p^b.2 := by
    calc
      _ < p^5*p*p^a.2*p^k := by gcongr
      _ = p^(a.2+k+6) := by rw [pow_add, pow_add]; ring
      _ ≤ p^b.2 := pow_le_pow_right₀ (by linarith) hn
  linarith

open Classical in
def excluded (p : ℝ) (K k : ℕ) (X : Finset ℝ) (z : ℝ) :=
  (X ×ˢ scales K).filter (obstructs p k z)

theorem excluded_card {K k₁ k₂ : ℕ} {p : ℝ} {X : Finset ℝ} (z : ℝ)
    (hp : 5 ≤ p) (hK : 200 ≤ K) (hk₁ : 16*k₁ ≤ K) (hk₂ : 1 ≤ k₂)
    (hsep : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 1/p^k₁ < |x-y|) :
    (excluded p K k₂ X z).card ≤ 11*k₂ := by
  classical
  let S := excluded p K k₂ X z
  by_cases hs : S.Nonempty
  · obtain ⟨a,ha,hmin⟩ := S.exists_min_image Prod.snd hs
    obtain ⟨ha',ha₁⟩ := Finset.mem_filter.mp ha
    obtain ⟨haX,haK⟩ := Finset.mem_product.mp ha'
    have hsub : S ⊆ {a.1} ×ˢ Finset.Ico a.2 (a.2+k₂+6) := by
      intro b hb
      obtain ⟨hb',hb₁⟩ := Finset.mem_filter.mp hb
      obtain ⟨hbX,hbK⟩ := Finset.mem_product.mp hb'
      have he : a.1 = b.1 := by
        by_contra hne
        have h₁ := scale_small hp hK hk₁ haK
        have h₂ := scale_small hp hK hk₁ hbK
        have h₃ := abs_sub_le a.1 z b.1
        rw [abs_sub_comm a.1 z] at h₃
        linarith only [h₁,h₂,h₃,hsep _ haX _ hbX hne,ha₁.2,hb₁.2]
      exact Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr he.symm,
        Finset.mem_Ico.mpr ⟨hmin b hb, obstructs_span hp ha₁ hb₁ he⟩⟩
    refine (Finset.card_le_card hsub).trans ?_
    rw [Finset.card_product,Finset.card_singleton, Nat.card_Ico]
    omega
  · change S.card ≤ _
    simp [Finset.not_nonempty_iff_eq_empty.mp hs]

def good (p : ℝ) (K k : ℕ) (X Z : Finset ℝ) :=
  (X ×ˢ scales K) \ Z.biUnion (excluded p K k X)

theorem good_mem {p : ℝ} {K k : ℕ} {X Z : Finset ℝ} {a : ℝ × ℕ} :
    a ∈ good p K k X Z ↔ a.1 ∈ X ∧ a.2 ∈ scales K ∧
      ∀ z ∈ Z, ¬ obstructs p k z a := by
  classical
  simp only [good,excluded,Finset.mem_sdiff,Finset.mem_biUnion,Finset.mem_product,Finset.mem_filter]
  grind

theorem good_card {K k₁ k₂ m : ℕ} {p : ℝ} {X Z : Finset ℝ}
    (hp : 5 ≤ p) (hK : 200 ≤ K) (hk₁ : 16*k₁ ≤ K) (hk₂ : 1 ≤ k₂)
    (hsep : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 1/p^k₁ < |x-y|) (hZ : Z.card ≤ 4*m) :
    X.card*(scales K).card ≤ (good p K k₂ X Z).card + 44*m*k₂ := by
  have hsize : (Z.biUnion (excluded p K k₂ X)).card ≤ 44*m*k₂ := by
    refine Finset.card_biUnion_le.trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (11*k₂) (fun z _ =>
      excluded_card z hp hK hk₁ hk₂ hsep)).trans ?_
    rw [smul_eq_mul]
    exact (Nat.mul_le_mul_right _ hZ).trans (by nlinarith)
  rw [← Finset.card_product]
  apply le_trans _ (Nat.add_le_add_left hsize _)
  exact Finset.card_le_card_sdiff_add_card

variable {R : Type*}

def wide (F : Jumps R) (p : ℝ) :=
  ((Finset.Icc (-2 : ℤ) 1) ×ˢ F.loc).image (fun a => p^a.1*a.2)

theorem wide_card (F : Jumps R) (p : ℝ) : (F.wide p).card ≤ 4*F.loc.card := by
  unfold wide
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product,Int.card_Icc]
  norm_num

theorem Pattern.wide_mem [CommRing R] {F : Jumps R} {p A : ℝ} {v : R}
    (h : F.Pattern p A v) (hp : 5 ≤ p) (hA : A ∈ Set.Icc (1 : ℝ) 2)
    {x : ℝ} (hx : x ∈ F.loc) {j : ℤ} (hl : 1/3 ≤ p^j*x) (hu : p^j*x ≤ 3*p) :
    p^j*x ∈ F.wide p := by
  have hp' : 1 ≤ p := by linarith
  have hp0 : 0 < p := by linarith
  obtain ⟨h₁,h₂⟩ := h.interior x hx
  have hx0 : 0 < x := by linarith [hA.1]
  refine Finset.mem_image.mpr ⟨(j,x),Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨?_,?_⟩,hx⟩,rfl⟩
  · by_contra! hn
    have hm : p^j*x ≤ 2/p^2 := by
      calc
        _ ≤ p^(-3 : ℤ)*(p*2) := mul_le_mul (zpow_le_zpow_right₀ hp' (by omega))
          (h₂.le.trans (by gcongr; exact hA.2)) hx0.le (by positivity)
        _ = 2/p^2 := by rw [zpow_neg]; norm_num; field_simp
    have ht := hl.trans hm
    field_simp at ht
    nlinarith
  · by_contra! hn
    have hm : p^(2 : ℤ)*1 ≤ p^j*x :=
      mul_le_mul (zpow_le_zpow_right₀ hp' (by omega))
        (by linarith [hA.1]) (by norm_num) (by positivity)
    norm_num at hm
    nlinarith

end DigitChanges.Jumps
