import DigitChanges.LocalWeight
import DigitChanges.LocalSamples

/-! Scale bounds and the persistent representative for a selected exponent. -/

noncomputable section
namespace DigitChanges.LocalCount
open Jumps

theorem edge_interval {K h i : ℕ} {p : ℝ} (hp : 5 ≤ p) (hh : h ∈ levels K)
    (hi : i ≤ K/1000) : (1/p^h)/100/p^(-(i : ℤ)) ≤ 1/p^(K/1000) := by
  have hp0 : 0 < p := by linarith
  have hh' : (90*K+999)/1000 ≤ h := (Finset.mem_Icc.mp hh).1
  have hle : p^i*p^(K/1000) ≤ p^h := by
    rw [← pow_add]
    exact pow_le_pow_right₀ (by linarith) (by omega)
  rw [scale_pow]
  field_simp
  nlinarith only [hle,show 0 < p^h by positivity]

theorem edge_distance {K h u i : ℕ} {p x c : ℝ} (hp : 5 ≤ p) (hK : 1000 ≤ K)
    (hh : h ∈ levels K) (hu : K ≤ u*8)
    (hd : 1/2 ≤ (c-x)*p^u ∧ (c-x)*p^u ≤ 3*p) :
    |p^(-(i : ℤ))*x - p^(-(i : ℤ))*c| < (1/p^h)/10000 := by
  have hp' : 1 ≤ p := by linarith
  have hp0 : 0 < p := by linarith
  have hu' := (Finset.mem_Icc.mp hh).2
  have hpow : 10000*(3*p)*p^h < p^u := by
    calc
      _ = 30000*p*p^h := by ring
      _ < p^8*p*p^h := by
        have hlt := lt_of_lt_of_le (by norm_num : (30000 : ℝ) < 5^8)
          (show (5 : ℝ)^8 ≤ p^8 by gcongr)
        gcongr
      _ = p^(8+1+h) := by rw [pow_add,pow_succ p 8]
      _ ≤ p^u := pow_le_pow_right₀ hp' (by omega)
  have hpos : 0 ≤ c-x := nonneg_of_mul_nonneg_left (by linarith [hd.1] : 0 ≤ (c-x)*p^u)
    (by positivity)
  rw [← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < p^(-(i : ℤ))),
    abs_sub_comm,abs_of_nonneg hpos,scale_pow]
  refine lt_of_le_of_lt (mul_le_of_le_one_left hpos (unit_pow hp i)) ?_
  refine lt_of_le_of_lt ((le_div_iff₀ (by positivity : 0 < p^u)).mpr hd.2) ?_
  field_simp
  linarith only [hpow]

variable {K p r h : ℕ} {F : Jumps (ZMod p)} {A : ℝ} {v a : ZMod p}
    {S : SampleType K p F} {z : ℝ × ℝ}

theorem edge_of_selected (H : Ready K p F A v a) (hS : Realized (F := F) S)
    (hh : h ∈ levels K) {q i : ℕ} (hi : i ≤ K/1000) (hq : q ∈ S.selected z)
    {c : ℝ} (hc : c = (p : ℝ)^(-(i : ℤ))*(z.1+(p : ℝ)^(-(q : ℤ))*z.2))
    (hgap : ∀ t ∈ F.shadow p K, |t-c| ≤ 1000*(1/(p:ℝ)^h) → |t-c| < (1/(p:ℝ)^h)/1000) :
    (F.truncated p K v).mass (fun t => |t-c| < (1/(p:ℝ)^h)/1000) ≠ 0 := by
  let : Fact p.Prime := ⟨H.prime⟩
  have hp : (5 : ℝ) ≤ p := by exact_mod_cast H.hp
  have hp0 : (0 : ℝ) < p := by linarith
  have hK : 1000 ≤ K := le_trans (by decide) H.hK
  have hK' : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  obtain ⟨_,_,b,hb,hz,hbq⟩ := S.selected_mem hq
  have hb' := (Finset.mem_product.mp hb).1
  obtain ⟨hx,hrep⟩ := hS.2.1 _ hb'
  have hu : K ≤ b.1.2 * 8 := by
    have hh' := (le_div_iff₀ hK').mp (hS.2.2.2 _ hb')
    rw [one_mul] at hh'
    exact_mod_cast hh'
  have hd := S.scale b hb'
  dsimp only at hd
  rw [hz,hbq,hS.1] at hd
  have ht : -(i : ℤ) ∈ tiles K := by rw [tiles,Finset.mem_Ico]; omega
  have hct : cut p K ≤ (p : ℝ)^(-(i : ℤ))*A := by
    rw [scale_pow]
    exact (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ p) (by omega : i ≤ 2*K))).trans
      (le_mul_of_one_le_right (by positivity) H.hA.1)
  have hsmall := edge_interval hp hh hi
  have hclr : 1 / (p : ℝ)^(K/1000) ≤ clearance F.loc.card := by
    obtain ⟨_,hk,_⟩ := scale_bounds H.hK hp
    exact fine_clear hp (by omega) H.hm (H.hlo.trans (by exact_mod_cast hk))
  obtain ⟨h₁,h₂⟩ := H.clear _ hx
  apply H.pattern.edge_mass (by linarith) (by linarith [H.hA.1]) ht hct
    (by positivity) hx _ hgap _ _ (hrep _ (by positivity) hsmall)
  · rw [hc]
    exact edge_distance hp hK hh hu hd
  · exact (add_le_add_right (hsmall.trans hclr) A).trans h₁
  · exact (add_le_add_right (hsmall.trans hclr) _).trans h₂

end DigitChanges.LocalCount
