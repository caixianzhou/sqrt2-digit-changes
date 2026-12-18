import DigitChanges.LocalEdge
import DigitChanges.Precision

/-! Good candidate edges have nonzero weights. -/

noncomputable section
namespace DigitChanges.LocalCount
open Jumps

theorem candidate_nonzero {K p r h : ℕ} {F : Jumps (ZMod p)} {A : ℝ} {v a : ZMod p}
    {S : SampleType K p F} {z : ℝ × ℝ} {bad : Finset (Finset (Atom K r))}
    (H : Ready K p F A v a) (hS : Realized (F := F) S) (hr : 30 < r) (hh : h ∈ levels K)
    (hgood : ∀ T : Finset (Atom K r), T.card = 2 → T ∉ bad →
      ∀ x ∈ F.shadow p K, |x-center p (factor z) T| < (1/(p:ℝ)^h)/1000 ∨
        1000*(1/(p:ℝ)^h) < |x-center p (factor z) T|) :
    ∀ e ∈ edges (residue (S.selected z) r) bad,
      edgeWeight (F.truncated p K v) p (factor z) h e.1 e.2 ≠ 0 := by
  intro e he
  obtain ⟨he,hbad⟩ := Finset.mem_filter.mp he
  obtain ⟨_,hi,hmod,hlt,hq⟩ := Finset.mem_filter.mp he
  obtain ⟨hq,hqr⟩ := Finset.mem_filter.mp hq
  have hne : e.1 ≠ e.2 := fun h => hlt.ne (congrArg (fun x : Atom K r => x.1.val) h)
  have heq : e.2.1.val % period = r := by
    calc
      _ = ((e.2.1.val-e.1.1.val) + e.1.1.val) % period := by
        rw [Nat.sub_add_cancel hlt.le]
      _ = r := by rw [Nat.add_mod,hmod,add_zero,Nat.mod_mod,hqr]
  have hneq : e.2.1.val % period ≠ 0 := by omega
  have hp : (0 : ℝ) < p := by
    have : 5 ≤ (p : ℝ) := by exact_mod_cast H.hp
    linarith
  apply edge_of_selected H hS hh hi hq
  · unfold center
    rw [Finset.sum_pair hne]
    simp only [factor,hmod,hneq,↓reduceIte,scale_pow]
    have hh' : (p : ℝ)^e.2.1.val = (p : ℝ)^(e.2.1.val-e.1.1.val) * (p : ℝ)^e.1.1.val := by
      rw [← pow_add,Nat.sub_add_cancel hlt.le]
    rw [hh']
    field_simp
  · intro t ht hle
    exact (hgood _ (Finset.card_pair hne) hbad t ht).resolve_right hle.not_gt

#print axioms candidate_nonzero
end DigitChanges.LocalCount
