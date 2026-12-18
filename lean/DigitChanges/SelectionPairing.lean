import DigitChanges.SelectionRecovery
import DigitChanges.SelectionJump
import DigitChanges.LocalInduction
import DigitChanges.Complements

/-! Construction of the pairing data from the actual truncated function.
The only graph-specific inputs are the annular good-pair condition and
nonvanishing on the retained candidate edges. -/

namespace DigitChanges.LocalCount
open Finset Jumps
open scoped Classical
noncomputable section
variable {K p r h : ℕ} {F : Jumps (ZMod p)} {A : ℝ} {v a : ZMod p}

private theorem retained_four (ready : Ready K p F A v a) (hr : 30 < r)
    (hr' : r+30 < period) (w : ℕ → ℝ) (hw : ∀ i, 1/3 ≤ w i ∧ w i ≤ 3*(p:ℝ))
    (hw' : ∀ i u : ℕ, period ∣ u → w (i+u) = w i) (hh : h ∈ levels K)
    (bad : Finset (Finset (Atom K r)))
    (hgood : ∀ S : Finset (Atom K r), S.card = 2 → S ∉ bad →
      ∀ x ∈ (F.truncated p K v).loc,
      |x-center p w S| < (1/(p:ℝ)^h)/1000 ∨ 1000*(1/(p:ℝ)^h) < |x-center p w S|)
    (b c d e : Atom K r) (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e)
    (hfree : ∀ X ∈ bad, ¬ X ⊆ ({b,c,d,e} : Finset (Atom K r)))
    (h₀ : ({b,c,d,e} : Finset (Atom K r)) ∉ D₀ (F.truncated p K v).loc (center p w)
      (1/(p:ℝ)^(K/250)) (1/(p:ℝ)^h))
    (h₁ : ({b,c,d,e} : Finset (Atom K r)) ∉ D₁ K F.loc (center p w) p (1/(p:ℝ)^h)) :
    let W := edgeWeight (F.truncated p K v) p w h (K := K) (r := r)
    W b c * W d e + W b d * W c e + W b e * W c d = 0 := by
  have hK : 10000 ≤ K := le_trans (by decide) ready.hK
  have hp : 5 ≤ (p:ℝ) := by exact_mod_cast ready.hp
  have hp1 : 1 ≤ (p:ℝ) := by linarith
  have : Fact p.Prime := ⟨ready.prime⟩
  let H := F.truncated p K v
  let T : Finset (Atom K r) := {b,c,d,e}
  let η := 1/(p:ℝ)^h
  let f := fun i u => center p w (complementary b c d e i u)
  have hη : 0 < η := by unfold η; positivity
  have hT : T.card = 4 := by simp [T,hbc,hbd,hbe,hcd,hce,hde]
  obtain ⟨hl,hu⟩ := center_window hK hp hr hr' w hw hh T hT
  have hbase : discrepancy (10*(p:ℝ)^2) (H.conv H) (fun _ => a) < 9*η := by
    have hk := (mem_Icc.mp hh).2
    have hh' : h ≤ K := by omega
    refine ready.base.trans_lt ?_
    have he : 1/(p:ℝ)^K ≤ η := one_div_le_one_div_of_le
      (by positivity) (pow_le_pow_right₀ hp1 hh')
    linarith
  have hcard := complementary_card hbc hbd hbe hcd hce hde
  have hpart := complementary_partition hbc hbd hbe hcd hce hde
  refine H.pairing_of_recovery (zmod_two_ne ready.hp) f hη hl hu hbase ?_ ?_ ?_ ?_
  · intro i j s t hne
    have hn : complementary b c d e i s ≠ complementary b c d e j t := by
      intro he
      obtain ⟨hi,hj⟩ := complementary_inj hbc hbd hbe hcd hce hde i j s t he
      exact hne.elim (fun h => h hi) (fun h => h hj)
    refine lt_of_le_of_lt ?_ (center_sep hK hp hr hr' w hw _ _
      ((hcard i s).le.trans (by decide)) ((hcard j t).le.trans (by decide)) hn)
    have := scale_ratio hK hp hh
    unfold η at *
    linarith
  · intro i
    obtain ⟨he,hd⟩ := hpart i false
    change center p w (complementary b c d e i false) +
      center p w (complementary b c d e i (!false)) = center p w T
    unfold T center
    rw [← sum_union hd,he]
  · intro i u x hx he
    have hs : complementary b c d e i u ⊆ T := by
      unfold T
      rw [← (hpart i u).1]
      exact subset_union_left
    exact (hgood _ (hcard i u) (fun h => hfree _ h hs) x hx).resolve_right he.not_gt
  · intro x hx y hy hyx hxy
    obtain ⟨X,Y,he,hd,hX,hY,hx',hy'⟩ := recover_pairs ready.pattern ready.hA hK hp hr hr'
      w hw hw' hh hT h₀ h₁ hx hy hyx hxy
    obtain ⟨i,u,hi,hj⟩ := complementary_complete hbc hbd hbe hcd hce hde X Y he hd hX hY
    rw [hi] at hx'
    rw [hj] at hy'
    exact ⟨i,u,hx',hy'⟩

/-- Construct all data of Proposition 5.2. The edge weights are literal
neighbourhood masses of the truncated pattern. -/
def buildPairing (ready : Ready K p F A v a) (hr : 30 < r)
    (hr' : r+30 < period) (w : ℕ → ℝ) (hw : ∀ i, 1/3 ≤ w i ∧ w i ≤ 3*(p:ℝ))
    (hw' : ∀ i u : ℕ, period ∣ u → w (i+u) = w i) (hh : h ∈ levels K)
    (Q : Finset ℕ) (bad : Finset (Finset (Atom K r)))
    (hgood : ∀ S : Finset (Atom K r), S.card = 2 → S ∉ bad →
      ∀ x ∈ (F.truncated p K v).loc,
      |x-center p w S| < (1/(p:ℝ)^h)/1000 ∨ 1000*(1/(p:ℝ)^h) < |x-center p w S|)
    (hne : ∀ e ∈ edges Q bad, edgeWeight (F.truncated p K v) p w h e.1 e.2 ≠ 0) :
    Pairing K F.loc.card r p Q bad := by
  have hK : 10000 ≤ K := le_trans (by decide) ready.hK
  have hp : 5 ≤ (p:ℝ) := by exact_mod_cast ready.hp
  have : Fact p.Prime := ⟨ready.prime⟩
  have hm := ready.pattern.card_pos (zmod_two_ne ready.hp) ready.ha hp ready.base
  have ht : (F.truncated p K v).loc.card ≤ 3*K*F.loc.card := by
    refine (F.truncated_card p K v).trans ?_
    nlinarith
  have hratio := scale_ratio hK hp hh
  have hη : 0 < 1/(p:ℝ)^h := by positivity
  have hsep := center_sep (K := K) hK hp hr hr' w hw
  refine ⟨edgeWeight (F.truncated p K v) p w h,
    D₀ (F.truncated p K v).loc (center p w) (1/(p:ℝ)^(K/250)) (1/(p:ℝ)^h),
    D₁ K F.loc (center p w) p (1/(p:ℝ)^h),
    ?_,?_,fun _ h => D₀_four h,fun _ h => D₁_four h,hne,
    retained_four ready hr hr' w hw hw' hh bad hgood⟩
  · refine D₀_card (by omega) (atom_count (by omega) r) _ _ _ _ ht ?_ ?_
    · intro S T hs ht' hst
      linarith [hsep S T hs.le ht'.le hst]
    · intro S T hs ht' hst
      linarith [hsep S T (by omega) (by omega) hst]
  · refine D₁_card (by omega) _ _ _ _ ?_
    intro S T hs ht' hst
    linarith [hsep S T hs.le ht'.le hst]

#print axioms buildPairing

end
end DigitChanges.LocalCount
