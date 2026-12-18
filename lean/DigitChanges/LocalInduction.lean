import DigitChanges.LocalNormalize
import DigitChanges.Induction

/-! Connect the finite local hypothesis to the two smaller scales used
in the induction. The remaining representation and geometry input is
specified only for normalized patterns, with no induction hypothesis. -/

namespace DigitChanges
namespace LocalCount
open Jumps
noncomputable section

abbrev SampleType (K p : ℕ) (F : Jumps (ZMod p)) :=
  Samples K F.loc.card (F.coarsen (1 / (p:ℝ)^(K/1000))).loc.card
    (F.coarsen (1 / (p:ℝ)^(K/L))).loc.card

/-- The selected representatives persist under refinement. -/
def Realized {K p : ℕ} {F : Jumps (ZMod p)} (S : SampleType K p F) : Prop :=
  S.p = (p:ℝ) ∧
  (∀ a ∈ S.good, a.1 ∈ F.loc ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1/(p:ℝ)^(K/1000) →
    F.anchor ε a.1 ∈ (F.coarsen ε).loc) ∧
  (∀ z ∈ S.pairs, 1/3 ≤ z.1 ∧ z.1 ≤ 3*(p:ℝ) ∧ z.2 ∈ F.loc) ∧
  ∀ a ∈ S.good, 1 ≤ (a.2:ℝ)*8/K

/-- The quantitative conditions available for each normalized large pattern. -/
structure Ready (K p : ℕ) (F : Jumps (ZMod p)) (A : ℝ) (v a : ZMod p) : Prop where
  pattern : F.Pattern p A v
  prime : p.Prime
  hp : 5 ≤ p
  hA : A ∈ Set.Icc (1:ℝ) 2
  clear : ∀ x ∈ F.loc, A + clearance F.loc.card ≤ x ∧ x + clearance F.loc.card ≤ p*A
  hK : (2000*G)^2 ≤ K
  hm : F.loc.card ≤ K^5
  hlo : 30*Real.logb p K + 20 ≤ (↑(K/L):ℝ)
  ha : a ≠ 0
  base : discrepancy (10*(p:ℝ)^2) ((F.truncated p K v).conv (F.truncated p K v))
    (fun _ => a) ≤ 1/(p:ℝ)^K

def HasSamples (K₀ : ℕ) : Prop :=
  ∀ {K p : ℕ} {F : Jumps (ZMod p)} {A : ℝ} {v a : ZMod p},
    K₀ ≤ K → Ready K p F A v a → ∃ S : SampleType K p F, Realized (F := F) S

def HasGeometry (K₀ : ℕ) : Prop :=
  ∀ {K p : ℕ} {F : Jumps (ZMod p)} {A : ℝ} {v a : ZMod p},
    K₀ ≤ K → Ready K p F A v a → ∀ S : SampleType K p F, Realized (F := F) S →
    ∀ z ∈ S.pairs, ∀ r, 30 < r → r+30 < period →
    K ≤ 2*C*period*(residue (S.selected z) r).card →
    Nonempty (GeometricInput K F.loc.card r (residue (S.selected z) r))

theorem reduction_of_admissible (K₀ : ℕ) (samples : HasSamples K₀) (geometry : HasGeometry K₀)
    {K m : ℕ} (hK₀ : K₀ ≤ K) (hK : (2000*G)^2 ≤ K) (hm : m^2 ≤ K^3)
    (h : LocalAdmissible K m) : Nonempty (Reduction LocalAdmissible K m) := by
  obtain ⟨p,hp,hp5,F,A,v,a,hA,ha,rfl,hF,hc,hbase⟩ := h.normalized
  have hpos : 1 ≤ K := le_trans (by decide) hK
  have hm' : F.loc.card ≤ K^5 := by
    have hh : 0 < F.loc.card := h.card_pos
    calc
      _ = F.loc.card^1 := (pow_one _).symm
      _ ≤ F.loc.card^2 := Nat.pow_le_pow_right hh (by decide)
      _ ≤ K^3 := hm
      _ ≤ K^5 := Nat.pow_le_pow_right hpos (by decide)
  obtain ⟨hl,hmid,hu⟩ := scale_bounds hK (by exact_mod_cast hp5 : (5:ℝ) ≤ p)
  have hmid' : (↑(K/L):ℝ) ≤ ↑(K/1000) := by exact_mod_cast hmid
  have hfirst := hF.admissible_coarse hp hp5 ha hA hpos hm' (hl.trans hmid') hu hbase
  have hsecond := hF.admissible_coarse hp hp5 ha hA hpos hm' hl
    ((Nat.mul_le_mul_left 16 hmid).trans hu) hbase
  have H : Ready K p F A v a := ⟨hF,hp,hp5,hA,hc,hK,hm',hl,ha,hbase⟩
  obtain ⟨S,hS⟩ := samples hK₀ H
  exact ⟨⟨_,_,hfirst,hsecond,S,
    fun z hz r hr hr' hh => Classical.choice (geometry hK₀ H S hS z hz r hr hr' hh)⟩⟩

/-- The exponent 3/2 for LocalAdmissible, conditional on two explicit inputs. -/
theorem local_bound_of_inputs (K₀ : ℕ) (samples : HasSamples K₀) (geometry : HasGeometry K₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ K m : ℕ, LocalAdmissible K m → c*(K:ℝ)^(3/2:ℝ) ≤ m :=
  local_induction LocalAdmissible K₀ (fun _ h => h.card_pos)
    (reduction_of_admissible K₀ samples geometry)

#print axioms local_bound_of_inputs

end
end LocalCount
end DigitChanges
