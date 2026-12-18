import DigitChanges.SelectionGraph

/-! Geometric elimination and counting the two exceptional families of Section 5. -/

namespace DigitChanges.LocalCount
open Finset
open scoped Classical
noncomputable section

private theorem inv_power_le {p : ℝ} (hp : 5 ≤ p) (i : ℕ) :
    0 < 1 / p^i ∧ 1 / p^i ≤ 1 :=
  ⟨by positivity, (div_le_iff₀ (by positivity)).mpr
    (by rw [one_mul]; exact one_le_pow₀ (by linarith))⟩

theorem eliminate_real {s t η p T₀ Tu TD : ℝ} {u d : ℕ}
    (hp : 5 ≤ p) (h₀ : |s+t-T₀| ≤ 10*η)
    (hu : |s+t/p^u-Tu| ≤ 10*η) (hd : |s+t/p^d-TD| ≤ 10*η) :
    |(1-1/p^d)*(T₀-Tu) - (1-1/p^u)*(T₀-TD)| ≤ 40*η := by
  have bound {i : ℕ} {x : ℝ} (hx : |x| ≤ 20*η) : |(1-1/p^i)*x| ≤ 20*η := by
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (inv_power_le hp i).2)]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      (sub_le_self _ (inv_power_le hp i).1.le)).trans hx
  have h₁ := bound (i := d) (x := (s+t/p^u-Tu)-(s+t-T₀))
    ((abs_sub _ _).trans (by linarith))
  have h₂ := bound (i := u) (x := (s+t/p^d-TD)-(s+t-T₀))
    ((abs_sub _ _).trans (by linarith))
  have he := (abs_sub _ _).trans (add_le_add h₁ h₂)
  convert he using 1
  · congr 1
    ring
  · ring

theorem recover_real {s t η p s' t' : ℝ} {d : ℕ}
    (hp : 5 ≤ p) (hd : 0 < d) (h₀ : |s+t-(s'+t')| ≤ 10*η)
    (hD : |s+t/p^d-(s'+t'/p^d)| ≤ 10*η) :
    |s-s'| ≤ 35*η ∧ ∀ u : ℕ, |t/p^u - t'/p^u| ≤ 25*η := by
  have h : 5 ≤ p^d := hp.trans (by
    simpa using pow_le_pow_right₀ (by linarith : 1 ≤ p) (show 1 ≤ d from hd))
  have hratio : 4/5 ≤ 1-1/p^d := by
    linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 5) h]
  have hsub : |(1-1/p^d)*(t-t')| ≤ 20*η := by
    rw [show (1-1/p^d)*(t-t') = (s+t-(s'+t')) - (s+t/p^d-(s'+t'/p^d)) by ring]
    exact (abs_sub _ _).trans (by linarith)
  rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ 1-1/p^d)] at hsub
  have ht : |t-t'| ≤ 25*η := by
    linarith [mul_le_mul_of_nonneg_right hratio (abs_nonneg (t-t'))]
  constructor
  · rw [show s-s' = (s+t-(s'+t')) - (t-t') by ring]
    exact (abs_sub _ _).trans (by linarith)
  · intro u
    rw [← sub_div,abs_div,abs_of_pos (by positivity : 0 < p^u)]
    exact (div_le_self (abs_nonneg _) (one_le_pow₀ (by linarith : 1 ≤ p))).trans ht

variable {V : Type*} [Fintype V] [DecidableEq V]

def closeSets (loc : Finset ℝ) (σ : Finset V → ℝ) (n : ℕ) (δ : ℝ) :=
  (univ.powersetCard n).filter (fun S => ∃ x ∈ loc, |x-σ S| ≤ δ)

omit [DecidableEq V] in
theorem mem_closeSets {loc : Finset ℝ} {σ : Finset V → ℝ} {n : ℕ} {δ : ℝ}
    {S : Finset V} : S ∈ closeSets loc σ n δ ↔ S.card = n ∧ ∃ x ∈ loc, |x-σ S| ≤ δ := by
  simp [closeSets]

theorem closeSets_card (loc : Finset ℝ) (σ : Finset V → ℝ) (n : ℕ) (δ : ℝ)
    (sep : ∀ S T, S.card = n → T.card = n → S ≠ T → 2*δ < |σ S-σ T|) :
    (closeSets loc σ n δ).card ≤ loc.card := by
  have H : ∀ S ∈ closeSets loc σ n δ, ∃ x ∈ loc, |x-σ S| ≤ δ :=
    fun _ h => (mem_closeSets.mp h).2
  choose! f hf he using H
  refine card_le_card_of_injOn f hf ?_
  intro S hS T hT hh
  by_contra hne
  have he' := he S hS
  rw [hh] at he'
  apply (sep S T (mem_closeSets.mp hS).1 (mem_closeSets.mp hT).1 hne).not_ge
  have h := abs_sub_le (σ S) (f T) (σ T)
  rw [abs_sub_comm (σ S) (f T)] at h
  exact h.trans (by linarith [he T hT])

def extensions (A : Finset (Finset V)) :=
  (A.biUnion fun S => univ.image (fun i => insert i S)).filter fun T => T.card = 4

theorem extensions_card (A : Finset (Finset V)) :
    (extensions A).card ≤ A.card * Fintype.card V := by
  refine (card_filter_le _ _).trans (card_biUnion_le_card_mul _ _ _ ?_)
  intro S _
  exact card_image_le.trans (le_of_eq card_univ)

theorem mem_extensions {A : Finset (Finset V)} {T S : Finset V} (hT : T.card = 4)
    (hS : S.card = 3) (hs : S ⊆ T) (ha : S ∈ A) : T ∈ extensions A := by
  obtain ⟨i,hI⟩ := card_eq_one.mp (show (T \ S).card = 1 by rw [card_sdiff_of_subset hs,hT,hS])
  have he : insert i S = T := by
    rw [← singleton_union,← hI,sdiff_union_of_subset hs]
  exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨S,ha,mem_image.mpr ⟨i,mem_univ _,he⟩⟩,hT⟩

def D₀ (loc : Finset ℝ) (σ : Finset V → ℝ) (δ η : ℝ) :=
  closeSets loc σ 4 δ ∪ extensions (closeSets loc σ 3 (100*η))

theorem D₀_card {K m : ℕ} (hK : 1 ≤ K) (hn : Fintype.card V ≤ K)
    (loc : Finset ℝ) (σ : Finset V → ℝ) (δ η : ℝ) (hl : loc.card ≤ 3*K*m)
    (sep₄ : ∀ S T, S.card = 4 → T.card = 4 → S ≠ T → 2*δ < |σ S-σ T|)
    (sep₃ : ∀ S T, S.card = 3 → T.card = 3 → S ≠ T → 200*η < |σ S-σ T|) :
    (D₀ loc σ δ η).card ≤ 6*K^2*m := by
  have h₁ := closeSets_card loc σ 4 δ sep₄
  have h₂ := closeSets_card loc σ 3 (100*η) (by
    intro S T hS hT hne
    linarith [sep₃ S T hS hT hne])
  refine (card_union_le _ _).trans
    ((Nat.add_le_add h₁ (extensions_card _)).trans ?_)
  calc
    _ ≤ 3*K*m + (3*K*m)*K := Nat.add_le_add hl (Nat.mul_le_mul (h₂.trans hl) hn)
    _ ≤ 3*K*m*K + (3*K*m)*K := Nat.add_le_add (Nat.le_mul_of_pos_right _ hK) le_rfl
    _ = _ := by ring

theorem D₀_four {loc : Finset ℝ} {σ : Finset V → ℝ} {δ η : ℝ} {S : Finset V}
    (h : S ∈ D₀ loc σ δ η) : S.card = 4 := by
  rcases mem_union.mp h with h|h
  · exact (mem_closeSets.mp h).1
  · exact (mem_filter.mp h).2

theorem D₀_avoid {loc : Finset ℝ} {σ : Finset V → ℝ} {δ η : ℝ} {T : Finset V}
    (h : T ∉ D₀ loc σ δ η) (ht : T.card = 4) {x : ℝ} (hx : x ∈ loc) :
    δ < |x-σ T| ∧ ∀ S ⊆ T, S.card = 3 → 100*η < |x-σ S| := by
  constructor
  · exact lt_of_not_ge fun he =>
      h (mem_union_left _ (mem_closeSets.mpr ⟨ht,x,hx,he⟩))
  · intro S hST hS
    exact lt_of_not_ge fun he => h (mem_union_right _
      (mem_extensions ht hS hST (mem_closeSets.mpr ⟨hS,x,hx,he⟩)))

/-- A group fixes both fundamental points, the first exponent and a
residue class of the second exponent. Exponents are offset by 5. -/
abbrev Label := ℝ × ℝ × ℕ × ℕ

def groups (K : ℕ) (F : Finset ℝ) :=
  F ×ˢ F ×ˢ range (K/200+6) ×ˢ range period

def firstPoint (p : ℝ) (g : Label) := p^5*g.1/p^g.2.2.1
def secondPoint (p : ℝ) (g : Label) (j : ℕ) := p^5*g.2.1/p^j

def patches (σ : Finset V → ℝ) (p η : ℝ) (g : Label) (j : ℕ) :=
  (univ.powersetCard 4).filter
    (fun S => |firstPoint p g + secondPoint p g j - σ S| ≤ 10*η)

def indices (K : ℕ) (σ : Finset V → ℝ) (p η : ℝ) (g : Label) :=
  (range (K/200+6)).filter (fun j => j % period = g.2.2.2 ∧ (patches σ p η g j).Nonempty)

def D₁ (K : ℕ) (F : Finset ℝ) (σ : Finset V → ℝ) (p η : ℝ) :=
  ((groups K F).filter (fun g => (indices K σ p η g).card < 40)).biUnion
    (fun g => (indices K σ p η g).biUnion (patches σ p η g))

omit [DecidableEq V] in
theorem mem_patches {σ : Finset V → ℝ} {p η : ℝ} {g : Label} {j : ℕ} {T : Finset V} :
    T ∈ patches σ p η g j ↔ T.card = 4 ∧
      |firstPoint p g + secondPoint p g j - σ T| ≤ 10*η := by simp [patches]

omit [DecidableEq V] in
theorem patches_card {σ : Finset V → ℝ} {η : ℝ}
    (sep : ∀ S T, S.card = 4 → T.card = 4 → S ≠ T → 20*η < |σ S-σ T|)
    (p : ℝ) (g : Label) (j : ℕ) :
    (patches σ p η g j).card ≤ 1 := by
  rw [card_le_one]
  intro S hS T hT
  obtain ⟨hs,ha⟩ := mem_patches.mp hS
  obtain ⟨ht,hb⟩ := mem_patches.mp hT
  by_contra hn
  apply (sep S T hs ht hn).not_ge
  have h₁ := abs_le.mp ha
  have h₂ := abs_le.mp hb
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem D₁_four {K : ℕ} {F : Finset ℝ} {σ : Finset V → ℝ} {p η : ℝ} {T : Finset V}
    (h : T ∈ D₁ K F σ p η) : T.card = 4 := by
  obtain ⟨_,_,h'⟩ := mem_biUnion.mp h
  obtain ⟨_,_,h''⟩ := mem_biUnion.mp h'
  exact (mem_patches.mp h'').1

theorem D₁_card {K : ℕ} (hK : 200 ≤ K) (F : Finset ℝ) (σ : Finset V → ℝ) (p η : ℝ)
    (sep : ∀ S T, S.card = 4 → T.card = 4 → S ≠ T → 20*η < |σ S-σ T|) :
    (D₁ K F σ p η).card ≤ 39*K*F.card^2*period := by
  have hgroup : (groups K F).card ≤ F.card^2*K*period := by
    simp only [groups,card_product,card_range]
    calc
      _ ≤ F.card * (F.card * (K * period)) := by gcongr; omega
      _ = _ := by ring
  refine (card_biUnion_le_card_mul _ _ 39 ?_).trans ?_
  · intro g hg
    have h₁ := (mem_filter.mp hg).2
    exact (card_biUnion_le_card_mul _ _ 1
      (fun j _ => patches_card sep p g j)).trans (by rw [mul_one]; omega)
  · refine (Nat.mul_le_mul_right _ ((card_filter_le _ _).trans hgroup)).trans ?_
    exact le_of_eq (by ring)

#print axioms eliminate_real
#print axioms recover_real
#print axioms D₀_card
#print axioms D₁_card

end
end DigitChanges.LocalCount
