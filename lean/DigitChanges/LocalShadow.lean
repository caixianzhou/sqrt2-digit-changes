import DigitChanges.LocalPair

/-! All possible cutoff locations, including any zero weights. -/

noncomputable section
namespace DigitChanges.Jumps
variable {R : Type*} {p : ℝ} {K : ℕ} {F : Jumps R}

def shadow (F : Jumps R) (p : ℝ) (K : ℕ) :=
  insert (cut p K)
    (((tiles K) ×ˢ F.loc).image (fun a => max (cut p K) (p^a.1*a.2)))

theorem shadow_card (F : Jumps R) (p : ℝ) (K : ℕ) :
    (F.shadow p K).card ≤ (2*K+5)*F.loc.card+1 := by
  unfold shadow
  refine (Finset.card_insert_le _ _).trans ?_
  rw [← card_tiles,← Finset.card_product]
  exact Nat.add_le_add_right Finset.card_image_le _

theorem shadow_mem {x : ℝ} (hx : x ∈ F.loc) {j : ℤ} (hj : j ∈ tiles K)
    (hcut : cut p K ≤ p^j*x) : p^j*x ∈ F.shadow p K :=
  Finset.mem_insert_of_mem (Finset.mem_image.mpr
    ⟨(j,x),Finset.mem_product.mpr ⟨hj,hx⟩,max_eq_right hcut⟩)

variable [CommRing R]

theorem truncated_sub_shadow (F : Jumps R) (p : ℝ) (K : ℕ) (v : R) :
    (F.truncated p K v).loc ⊆ F.shadow p K := by
  intro x hx
  obtain ⟨o,ho,he⟩ := Finset.mem_image.mp (mem_collect.mp hx).1
  cases o with
  | none => exact Finset.mem_insert.mpr (Or.inl he.symm)
  | some a =>
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨a,Finset.some_mem_insertNone.mp ho,he⟩)

theorem mass_congr (F : Jumps R) {P Q : ℝ → Prop}
    (h : ∀ t ∈ F.loc, P t ↔ Q t) : F.mass P = F.mass Q := by
  classical
  exact Finset.sum_congr rfl (fun t ht => by simp only [h t ht])

end DigitChanges.Jumps
