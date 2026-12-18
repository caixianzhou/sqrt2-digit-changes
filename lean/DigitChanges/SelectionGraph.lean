import DigitChanges.SelectionScales
import DigitChanges.Selection

/-! Averaging over precisions and counting the good edges in Section 4.
The numerical obstruction uses the two distinct exceptional bounds of Section 5. -/

namespace DigitChanges.LocalCount
open Finset
open scoped Classical
noncomputable section

def lower (K : ℕ) := (90*K+999)/1000
def levels (K : ℕ) := Icc (lower K) (105*K/1000)

def triggers (p x y : ℝ) (h : ℕ) : Prop :=
  1/1000 ≤ |x-y| * p^h ∧ |x-y| * p^h ≤ 1000

private theorem level_gap {p x y : ℝ} {h j : ℕ} (hp : 5 ≤ p)
    (hh : triggers p x y h) (hj : triggers p x y j) : h < j+9 := by
  by_contra! hn
  have he := (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by linarith : 1 ≤ p) hn) (abs_nonneg (x-y))).trans hh.2
  rw [pow_add, ← mul_assoc] at he
  have hl : (1:ℝ)/1000 * 5^9 ≤ |x-y| *p^j*p^9 := by
    exact mul_le_mul hj.1 (by gcongr) (by norm_num) (by positivity)
  linarith

private theorem center_unique {K h j : ℕ} {p x y z : ℝ} (hp : 5 ≤ p)
    (hh : h ∈ levels K) (hj : j ∈ levels K)
    (ht : triggers p x y h) (hu : triggers p x z j) :
    |y-z| *p^(lower K) ≤ 2000 := by
  have h₁ := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀
    (by linarith : 1 ≤ p) (mem_Icc.mp hh).1) (abs_nonneg (x-y))).trans ht.2
  have h₂ := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀
    (by linarith : 1 ≤ p) (mem_Icc.mp hj).1) (abs_nonneg (x-z))).trans hu.2
  have h₃ := mul_le_mul_of_nonneg_right (abs_sub_le y x z)
    (by positivity : 0 ≤ p^(lower K))
  rw [abs_sub_comm y x, add_mul] at h₃
  linarith

/-- The annuli in Lemma 4.3. Separation is only required on the centers
which actually occur. Each jump triggers at most nine pairs (h, center). -/
theorem few_bad {ι : Type*} [DecidableEq ι] {K m : ℕ} {p : ℝ}
    (hK : 1000 ≤ K) (hp : 5 ≤ p)
    (loc : Finset ℝ) (hn : loc.card ≤ 3*K*m)
    (bad : ℕ → Finset ι) (center : ι → ℝ)
    (sep : ∀ h ∈ levels K, ∀ a ∈ bad h, ∀ j ∈ levels K, ∀ b ∈ bad j, a ≠ b →
      2000 < |center a - center b| * p^(lower K))
    (cause : ∀ h ∈ levels K, ∀ a ∈ bad h, ∃ x ∈ loc, triggers p x (center a) h) :
    ∃ h ∈ levels K, (bad h).card ≤ 2000*m := by
  let events := (levels K).sigma bad
  let T (x : ℝ) := events.filter fun e => triggers p x (center e.2) e.1
  have hT : ∀ x ∈ loc, (T x).card ≤ 9 := by
    intro x _
    rw [← card_range 9]
    refine card_le_card_of_injOn (fun e => e.1 % 9)
      (fun _ _ => mem_range.mpr (Nat.mod_lt _ (by decide : 0 < 9))) ?_
    rintro ⟨h,a⟩ ha ⟨j,b⟩ hb he
    obtain ⟨ha,ht⟩ := mem_filter.mp ha
    obtain ⟨hb,hu⟩ := mem_filter.mp hb
    obtain ⟨hh,ha⟩ := mem_sigma.mp ha
    obtain ⟨hj,hb⟩ := mem_sigma.mp hb
    have heq : a = b := by
      by_contra hn'
      exact (sep h hh a ha j hj b hb hn').not_ge (center_unique hp hh hj ht hu)
    have hjh : h = j := by
      subst b
      have h₁ : h < j + 9 := level_gap hp ht hu
      have h₂ : j < h + 9 := level_gap hp hu ht
      change h % 9 = j % 9 at he
      omega
    subst j b
    rfl
  have hs : events ⊆ loc.biUnion T := by
    rintro ⟨h,a⟩ he
    obtain ⟨hh,ha⟩ := mem_sigma.mp he
    obtain ⟨x,hx,ht⟩ := cause h hh a ha
    exact mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨he,ht⟩⟩
  have hlev : 14*K ≤ 1000*(levels K).card := by
    unfold levels lower
    rw [Nat.card_Icc]
    omega
  by_contra! h
  have hsum : (levels K).card*(2000*m+1) ≤ events.card := by
    unfold events
    rw [card_sigma, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun i hi => h i hi
  have ht := (card_le_card hs).trans
    ((card_biUnion_le_card_mul _ _ _ hT).trans (Nat.mul_le_mul_right 9 hn))
  nlinarith only [hsum,ht,Nat.mul_le_mul_right (2000*m+1) hlev, hK, Nat.zero_le (K*m)]

/-- Atoms are their exponents. The two residue classes distinguish the families. -/
abbrev Atom (K r : ℕ) :=
  {i : Fin (2*(K/1000)+5) // (i.val ≤ K/1000 ∧ i.val % period = 0) ∨ i.val % period = r}

variable {K r m : ℕ}

theorem atom_count (hK : 1000 ≤ K) (r : ℕ) : Fintype.card (Atom K r) ≤ K := by
  refine (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans ?_
  rw [Fintype.card_fin]
  omega

def candidates (K r : ℕ) (Q : Finset ℕ) : Finset (Atom K r × Atom K r) :=
  univ.filter fun e => e.1.1.val ≤ K/1000 ∧ e.1.1.val % period = 0 ∧
    e.1.1.val < e.2.1.val ∧ e.2.1.val - e.1.1.val ∈ Q

theorem candidate_count (Q : Finset ℕ) (r : ℕ)
    (hq : ∀ q ∈ Q, 10 ≤ q ∧ q ≤ K / 1000 + 4 ∧ q % period = r)
    (large : K ≤ 2*C*period*Q.card) :
    2*K^2 ≤ G*(candidates K r Q).card := by
  let I := range (K/1000/period + 1)
  have hI : K ≤ 1000*period*I.card := by
    simp only [I,card_range]
    have h₁ := Nat.lt_mul_div_succ (K/1000) period_pos
    have h₂ := Nat.lt_mul_div_succ K (by decide : 0 < 1000)
    rw [mul_assoc]
    omega
  have hs : (I ×ˢ Q).card ≤ (candidates K r Q).card := by
    refine card_le_card_of_surjOn
      (fun e => (e.1.1.val / period, e.2.1.val - e.1.1.val)) ?_
    rintro ⟨i,q⟩ h
    obtain ⟨hi,hq'⟩ := mem_product.mp h
    obtain ⟨hq₁,hq₂,hq₃⟩ := hq q hq'
    have hi' : i * period ≤ K/1000 :=
      (Nat.le_div_iff_mul_le period_pos).mp (Nat.le_of_lt_succ (mem_range.mp hi))
    have he : i * period % period = 0 := Nat.mul_mod_left _ _
    have he' : (i * period + q) % period = r := by
      rw [Nat.add_mod,he,zero_add, Nat.mod_mod,hq₃]
    let a : Atom K r := ⟨⟨i*period,by omega⟩,Or.inl ⟨hi',he⟩⟩
    let b : Atom K r := ⟨⟨i*period+q,by omega⟩,Or.inr he'⟩
    refine ⟨(a,b),mem_filter.mpr ⟨mem_univ _,hi',he,?_,?_⟩,?_⟩
    · change i*period < i*period+q
      omega
    · change i*period + q - i*period ∈ Q
      simpa using hq'
    · exact Prod.ext (Nat.mul_div_cancel _ period_pos) (Nat.add_sub_cancel_left _ _)
  rw [card_product] at hs
  calc
    _ ≤ 2*(1000*period*I.card)*(2*C*period*Q.card) := by
      rw [pow_two, ← mul_assoc]; gcongr
    _ = G*(I.card*Q.card) := by unfold G; ring
    _ ≤ _ := Nat.mul_le_mul_left _ hs

def edges (Q : Finset ℕ) (bad : Finset (Finset (Atom K r))) :=
  (candidates K r Q).filter fun e => ({e.1,e.2} : Finset (Atom K r)) ∉ bad

theorem removed_count (Q : Finset ℕ) (bad : Finset (Finset (Atom K r))) :
    (candidates K r Q).card ≤ (edges Q bad).card + bad.card := by
  let cut := (candidates K r Q).filter fun e => ({e.1,e.2} : Finset (Atom K r)) ∈ bad
  have hh : cut.card ≤ bad.card := by
    refine card_le_card_of_injOn (fun e => {e.1,e.2}) (fun _ h => (mem_filter.mp h).2) ?_
    rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd he
    have ha : a.1.val < b.1.val := (mem_filter.mp (mem_filter.mp hab).1).2.2.2.1
    have hc : c.1.val < d.1.val := (mem_filter.mp (mem_filter.mp hcd).1).2.2.2.1
    change ({a,b} : Finset (Atom K r)) = {c,d} at he
    have h₁ : a ∈ ({c,d} : Finset (Atom K r)) := he ▸ mem_insert_self _ _
    have h₂ : b ∈ ({c,d} : Finset (Atom K r)) := he ▸ mem_insert_of_mem (mem_singleton_self _)
    simp only [mem_insert, mem_singleton] at h₁ h₂
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> first | rfl | omega
  have he : cut.card + (edges Q bad).card = (candidates K r Q).card :=
    card_filter_add_card_filter_not (s := candidates K r Q) (fun e => {e.1,e.2} ∈ bad)
  omega

theorem edge_count (Q : Finset ℕ) (bad : Finset (Finset (Atom K r)))
    (hq : ∀ q ∈ Q, 10 ≤ q ∧ q ≤ K / 1000 + 4 ∧ q % period = r)
    (large : K ≤ 2*C*period*Q.card) (hb : bad.card ≤ 2000*m)
    (hK : (2000*G)^2 ≤ K) (hm : m^2 ≤ K^3) :
    K^2 ≤ G*(edges Q bad).card := by
  have h₁ : G*bad.card ≤ K^2 := by
    by_contra! hlt
    have hh : (G*bad.card)^2 ≤ (K^2)^2 := by
      calc
        _ ≤ (G*(2000*m))^2 := by gcongr
        _ = (2000*G)^2*m^2 := by ring
        _ ≤ K*K^3 := by gcongr
        _ = _ := by ring
    exact (pow_lt_pow_left₀ hlt (Nat.zero_le _) (by decide : (2:ℕ) ≠ 0)).not_ge hh
  have h₂ := (candidate_count Q r hq large).trans (Nat.mul_le_mul_left G (removed_count Q bad))
  rw [mul_add] at h₂
  omega

/-- Exactly the nonzero-weight and pairing conclusions needed at one common
precision, before any six vertices have been selected. -/
structure Pairing (K m r p : ℕ) (Q : Finset ℕ) (bad : Finset (Finset (Atom K r))) where
  W : Atom K r → Atom K r → ZMod p
  D₀ : Finset (Finset (Atom K r))
  D₁ : Finset (Finset (Atom K r))
  card₀ : D₀.card ≤ 6*K^2*m
  card₁ : D₁.card ≤ 39*K*m^2*period
  four₀ : ∀ T ∈ D₀, T.card = 4
  four₁ : ∀ T ∈ D₁, T.card = 4
  nz : ∀ e ∈ edges Q bad, W e.1 e.2 ≠ 0
  vanish : ∀ a b c d : Atom K r, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    (∀ T ∈ bad, ¬ T ⊆ ({a,b,c,d} : Finset (Atom K r))) →
    ({a,b,c,d} : Finset (Atom K r)) ∉ D₀ → ({a,b,c,d} : Finset (Atom K r)) ∉ D₁ →
    W a b * W c d + W a c * W b d + W a d * W b c = 0

private theorem six_nz {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) : (6 : ZMod p) ≠ 0 := by
  have h : ¬ p ∣ 6 := by
    rw [show 6 = 2*3 by decide, hp.dvd_mul]
    exact fun h => h.elim (fun h => by have := Nat.le_of_dvd (by decide) h; omega)
      (fun h => by have := Nat.le_of_dvd (by decide) h; omega)
  simpa using (mt (ZMod.natCast_eq_zero_iff 6 p).mp h)

/-- The annular exclusion data and the two geometric inputs. Pairing is
only required at precisions surviving the averaging estimate. -/
structure GeometricInput (K m r : ℕ) (Q : Finset ℕ) where
  p : ℕ
  prime : p.Prime
  hp : 5 ≤ p
  loc : Finset ℝ
  count : loc.card ≤ 3*K*m
  bad : ℕ → Finset (Finset (Atom K r))
  center : Finset (Atom K r) → ℝ
  two : ∀ h ∈ levels K, ∀ T ∈ bad h, T.card = 2
  sep : ∀ h ∈ levels K, ∀ a ∈ bad h, ∀ j ∈ levels K, ∀ b ∈ bad j, a ≠ b →
    2000 < |center a - center b| * (p : ℝ)^(lower K)
  cause : ∀ h ∈ levels K, ∀ a ∈ bad h, ∃ x ∈ loc, triggers p x (center a) h
  pairing : ∀ h ∈ levels K, (bad h).card ≤ 2000*m → Pairing K m r p Q (bad h)

/-- The integer form of equation (remain). The constants 62160 and 14040
include the contribution from the four-term exceptions near jumps. -/
theorem obstruction (Q : Finset ℕ) (inp : GeometricInput K m r Q)
    (hq : ∀ q ∈ Q, 10 ≤ q ∧ q ≤ K / 1000 + 4 ∧ q % period = r)
    (large : K ≤ 2*C*period*Q.card)
    (hK : (2000*G)^2 ≤ K) (hm : m^2 ≤ K^3) :
    K^6 ≤ G^3*(15*K^5+62160*m*K^4+14040*period*K^3*m^2) := by
  have hK' : 1000 ≤ K := le_trans (by decide) hK
  obtain ⟨h,hh,hb⟩ := few_bad hK' (by exact_mod_cast inp.hp : (5:ℝ) ≤ inp.p)
    inp.loc inp.count inp.bad inp.center inp.sep inp.cause
  have he := edge_count Q (inp.bad h) hq large hb hK hm
  let T := inp.pairing h hh hb
  have : Fact inp.p.Prime := ⟨inp.prime⟩
  have hc := six_point_obstruction (six_nz inp.prime inp.hp)
    (edges Q (inp.bad h)) (inp.bad h) (T.D₀ ∪ T.D₁) T.W (inp.two h hh)
    (fun X hX => (mem_union.mp hX).elim (T.four₀ X) (T.four₁ X)) T.nz
    (fun a b c d ab ac ad bc bd cd ht hn =>
      T.vanish a b c d ab ac ad bc bd cd ht
        (fun h => hn (mem_union_left _ h)) (fun h => hn (mem_union_right _ h)))
  have hn := atom_count hK' r
  have hd := (card_union_le _ _).trans (Nat.add_le_add T.card₀ T.card₁)
  calc
    K^6 = (K^2)^3 := by ring
    _ ≤ (G*(edges Q (inp.bad h)).card)^3 := by gcongr
    _ = G^3*(edges Q (inp.bad h)).card^3 := by ring
    _ ≤ _ := by
      refine Nat.mul_le_mul_left _ (hc.trans ?_)
      calc
        _ ≤ 15*K^5 + 30*(2000*m)*K^4 + 360*(6*K^2*m+39*K*m^2*period)*K^2 := by gcongr
        _ = _ := by ring

#print axioms few_bad
#print axioms candidate_count
#print axioms edge_count
#print axioms obstruction

end
end DigitChanges.LocalCount
