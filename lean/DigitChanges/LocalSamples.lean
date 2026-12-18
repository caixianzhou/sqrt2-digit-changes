import DigitChanges.LocalRepresentation
import DigitChanges.LocalInduction

/-! Lemma 3.3 supplies the full input for Section 4. -/

noncomputable section
namespace DigitChanges.LocalCount
open Jumps

set_option maxHeartbeats 900000 in
/-- A sample, including its geometric provenance, for every normalized pattern. -/
theorem hasSamples (K₀ : ℕ) : HasSamples K₀ := by
  classical
  intro K p F A v a _ H
  let : Fact p.Prime := ⟨H.prime⟩
  have hp : 5 ≤ (p : ℝ) := by exact_mod_cast H.hp
  have hp0 : (0 : ℝ) < p := by linarith
  have hK : 200 ≤ K := le_trans (by decide) H.hK
  have hK' : 0 < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hL : 1 ≤ K/L := by
    have h : L ≤ K := le_trans (by decide) H.hK
    exact Nat.div_pos h Lpos
  obtain ⟨_,hk,hk₁⟩ := scale_bounds H.hK hp
  have hk₂ := (Nat.mul_le_mul_left 16 hk).trans hk₁
  have hd := fine_clear hp (show 1 ≤ K by omega) H.hm H.hlo
  let k₁ := K/1000
  let k₂ := K/L
  let δ₁ := 1 / (p : ℝ)^k₁
  let δ₂ := 1 / (p : ℝ)^k₂
  obtain ⟨X,hX,hcard,hsep,hrep⟩ := F.representatives δ₁
  let Y := (F.coarsen δ₂).loc
  let D := good p K k₂ X (F.wide p)
  let label (i : Fin Y.card) := (Y.equivFin.symm i).val
  have hlabel (i : Fin Y.card) : label i ∈ Y := (Y.equivFin.symm i).property
  have hchoose (b : Triple Y.card) (hb : b.1 ∈ D) :
      ∃ u q, F.Record p k₁ k₂ b.1.1 b.1.2 (label b.2) u q := by
    obtain ⟨hx,hr,hg⟩ := good_mem.mp hb
    exact H.pattern.representation hp (zmod_two_ne H.hp) H.hA H.clear hK hk₁ hk₂ hd hr
      (hX hx) (hrep _ hx) hg (hlabel _) H.base
  choose! pair q hrec using hchoose
  let S : SampleType K p F := {
    p := p
    hp := hp
    good := D
    enough := by
      rw [← hcard]
      exact good_card hp hK hk₁ hL hsep (F.wide_card p)
    separated := fun b hb c hc => hsep _ (good_mem.mp hb).1 _ (good_mem.mp hc).1
    pairs := F.labelPairs p
    size := F.labelPairs_card p
    pair := pair
    q := q
    mem := fun b hb => (hrec b hb).mem
    v := fun b hb => (hrec b hb).bounds
    small := fun b hb => (hrec b hb).small
    near := fun b hb => (hrec b hb).near
    scale := fun b hb => (hrec b hb).scale
    gap := fun b hb => (hrec b hb).gap
    disjoint := by
      intro b c hb he hs
      have hc : c.1 ∈ D := he ▸ hb
      have h₁ := (hrec b hb).window
      have h₂ := (hrec c hc).window
      rw [he,hs] at h₁
      have heq := inWindow_unique (by positivity : 0 < 1 / (p : ℝ)^c.1.2)
        (by unfold δ₂; positivity : 0 < δ₂) (hlabel b.2) (hlabel c.2) h₁ h₂
      exact Y.equivFin.symm.injective (Subtype.ext heq)
  }
  refine ⟨S,rfl,?_,?_,?_⟩
  · intro b hb
    have hx := (good_mem.mp (show b ∈ D from hb)).1
    refine ⟨hX hx,fun ε _ hε => ?_⟩
    exact mem_collect.mpr ⟨Finset.mem_image_of_mem _ (hX hx),hrep _ hx ε hε⟩
  · intro z hz
    exact labelPairs_mem (show z ∈ F.labelPairs p from hz)
  · intro b hb
    have hr := (Finset.mem_Icc.mp (good_mem.mp (show b ∈ D from hb)).2.1).1
    rw [le_div_iff₀ hK',one_mul]
    exact_mod_cast (show K ≤ b.2*8 by omega)

#print axioms hasSamples
end DigitChanges.LocalCount
