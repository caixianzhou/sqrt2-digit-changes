import DigitChanges.SelectionPairing
import DigitChanges.LocalCandidate
import DigitChanges.LocalSamples

noncomputable section
namespace DigitChanges.LocalCount
open Finset Jumps
open scoped Classical

def badPairs {K r : ℕ} (p : ℝ) (w : ℕ → ℝ) (S : Finset ℝ) (h : ℕ) :=
  (univ : Finset (Finset (Atom K r))).filter
    (fun T => T.card = 2 ∧ ∃ x ∈ S, triggers p x (center p w T) h)

theorem outside_bad {K r h : ℕ} {p : ℝ} (hp : 0 < p)
    (w : ℕ → ℝ) (S : Finset ℝ) (T : Finset (Atom K r)) (ht : T.card = 2)
    (he : T ∉ badPairs p w S h) (x : ℝ) (hx : x ∈ S) :
    |x-center p w T| < (1/p^h)/1000 ∨ 1000*(1/p^h) < |x-center p w T| := by
  by_contra! hn
  apply he
  refine mem_filter.mpr ⟨mem_univ _,ht,x,hx,?_⟩
  unfold triggers
  constructor
  · have h1 := hn.1
    rw [div_right_comm, div_le_iff₀ (by positivity)] at h1
    exact h1
  · have h2 := hn.2
    rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)] at h2
    exact h2

theorem center_far {K r : ℕ} {p : ℝ} (hK : 10000 ≤ K) (hp : 5 ≤ p)
    (hr : 30 < r) (hr' : r+30 < period) (w : ℕ → ℝ)
    (hw : ∀ i, 1/3 ≤ w i ∧ w i ≤ 3*p)
    (A B : Finset (Atom K r)) (ha : A.card = 2) (hb : B.card = 2) (hne : A ≠ B) :
    2000 < |center p w A - center p w B| * p^(lower K) := by
  have hp0 : 0 < p := by linarith
  have hs := center_sep hK hp hr hr' w hw A B (by omega) (by omega) hne
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity)] at hs
  have hd : 5^4 * p^(K/250) ≤ p^(lower K) := by
    calc
      _ ≤ p^4 * p^(K/250) := by gcongr
      _ = p^(4+K/250) := (pow_add _ _ _).symm
      _ ≤ _ := by unfold lower; gcongr <;> first | omega | linarith
  have := mul_le_mul_of_nonneg_left hd (abs_nonneg (center p w A - center p w B))
  linarith

theorem Ready.shadow_bound {K p : ℕ} {F : Jumps (ZMod p)} {A : ℝ} {v a : ZMod p}
    (H : Ready K p F A v a) : (F.shadow p K).card ≤ 3*K*F.loc.card := by
  let : Fact p.Prime := ⟨H.prime⟩
  have hK : 10000 ≤ K := le_trans (by decide) H.hK
  have hm := H.pattern.card_pos (zmod_two_ne H.hp) H.ha (by exact_mod_cast H.hp) H.base
  apply (shadow_card F p K).trans
  nlinarith [Nat.mul_le_mul_right F.loc.card hK]

def PairingConstruction : Prop :=
  ∀ {K p r h : ℕ} {F : Jumps (ZMod p)} {A : ℝ} {v a : ZMod p},
    Ready K p F A v a → 30 < r → r+30 < period →
    ∀ w : ℕ → ℝ, (∀ i, 1/3 ≤ w i ∧ w i ≤ 3*(p:ℝ)) →
    (∀ i u : ℕ, period ∣ u → w (i+u) = w i) → h ∈ levels K →
    ∀ (Q : Finset ℕ) (bad : Finset (Finset (Atom K r))),
    (∀ S : Finset (Atom K r), S.card = 2 → S ∉ bad → ∀ x ∈ (F.truncated p K v).loc,
      |x-center p w S| < (1/(p:ℝ)^h)/1000 ∨ 1000*(1/(p:ℝ)^h) < |x-center p w S|) →
    (∀ e ∈ edges Q bad, edgeWeight (F.truncated p K v) p w h e.1 e.2 ≠ 0) →
    Nonempty (Pairing K F.loc.card r p Q bad)

theorem geometry_of_pairing (build : PairingConstruction) (K₀ : ℕ) : HasGeometry K₀ := by
  intro K p F A v a _ H S hS z hz r hr hr' _
  let w := factor z
  have hp : (5:ℝ) ≤ p := by exact_mod_cast H.hp
  have hw (i : ℕ) : 1/3 ≤ w i ∧ w i ≤ 3*(p:ℝ) := by
    obtain ⟨hl,hu,hv⟩ := hS.2.2.1 z hz
    have h := H.pattern.interior z.2 hv
    have he := mul_le_mul_of_nonneg_left H.hA.2 (Nat.cast_nonneg p)
    unfold w factor
    split_ifs
    · exact ⟨hl,hu⟩
    · constructor <;> linarith [H.hA.1]
  let loc := F.shadow p K
  let bad := badPairs (K:=K) (r:=r) p w loc
  have ht : ∀ h, ∀ T ∈ bad h, T.card = 2 := fun _ _ hh => (mem_filter.mp hh).2.1
  refine ⟨⟨p,H.prime,H.hp,loc,H.shadow_bound,bad,center p w,
    fun h _ => ht h,?_,?_,?_⟩⟩
  · intro h _ B hB j _ D hD hn
    exact center_far (le_trans (by decide) H.hK) hp hr hr' w hw B D (ht h B hB) (ht j D hD) hn
  · exact fun _ _ _ hh => (mem_filter.mp hh).2.2
  · intro h hh _
    have hg := outside_bad (h:=h) (K:=K) (r:=r) (by linarith : (0:ℝ) < p) w loc
    exact Classical.choice (build H hr hr' w hw (factor_shift z) hh _ (bad h)
      (fun T hT hn x hx => hg T hT hn x (F.truncated_sub_shadow p K v hx))
      (candidate_nonzero H hS hr hh hg))

theorem pairing_construction : PairingConstruction :=
  fun ready hr hr' w hw hw' hh Q bad hgood hne =>
    ⟨buildPairing ready hr hr' w hw hw' hh Q bad hgood hne⟩

theorem jump_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ K m : ℕ, LocalAdmissible K m → c*(K:ℝ)^(3/2:ℝ) ≤ m :=
  local_bound_of_inputs 0 (hasSamples 0) (geometry_of_pairing pairing_construction 0)

#print axioms jump_bound
end DigitChanges.LocalCount
