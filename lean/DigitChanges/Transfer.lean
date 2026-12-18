import DigitChanges.TransferBounds
import DigitChanges.TransferError
import DigitChanges.TransferRows
import DigitChanges.LocalAdmissible
import DigitChanges.ModularStep

/-!
The global transfer, including the extraction of actual integer indices.
The two external inputs used in this file are the local jump bound and
a quantitative supply of primes. They are displayed as propositions
on the data where they enter.
-/
noncomputable section
namespace DigitChanges
open PathScale Filter Finset

def PrimeSupply (b : ℕ) (a : ℤ) : Prop :=
  ∃ α : ℝ, 0 < α ∧ ∀ᶠ N : ℕ in atTop, ∃ P : Finset ℕ,
    α * R N / (L N)^2 ≤ (P.card:ℝ) ∧
    ∀ p ∈ P, p.Prime ∧ 5 ≤ p ∧ (p:ℝ) ≤ R N / (100 * L N) ∧
      (b:ZMod p) ≠ 0 ∧ (a:ZMod p)^((p-1)/2) = -1

def LocalJumpBound : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ K m : ℕ, LocalAdmissible K m → c*(K:ℝ)^(3/2:ℝ) ≤ m

namespace Transfer
variable {N p : ℕ} {c : ℝ} {E : Finset ℕ}

def κ (c : ℝ) : ℝ := c * (1/4096:ℝ)^(3/2:ℝ)

theorem κ_pos (hc : 0 < c) : 0 < κ c := by unfold κ; positivity

theorem Good.active_count (h : Good N p) (hc : 0 < c)
    (hj : ∀ K m : ℕ, LocalAdmissible K m → c*(K:ℝ)^(3/2:ℝ) ≤ m)
    {m : ℕ} (hm : LocalAdmissible (k N p/2) m) : B (κ c) N ≤ m := by
  have hh := h.hpos
  have hk := κ_pos hc
  have he : H N * Real.sqrt (H N) = H N ^ (3/2:ℝ) := by
    rw [Real.sqrt_eq_rpow, show (3/2:ℝ) = 1 + 1/2 by norm_num,Real.rpow_add hh,Real.rpow_one]
  apply Nat.cast_le (α:=ℝ) |>.mp
  calc
    ((B (κ c) N:ℕ):ℝ) ≤ κ c * H N * Real.sqrt (H N) := Nat.floor_le (by positivity)
    _ = c * (H N / 4096) ^ (3/2:ℝ) := by
      rw [mul_assoc,he,κ,mul_assoc,← Real.mul_rpow (by norm_num) hh.le]
      congr 2
      ring
    _ ≤ c * ((k N p / 2:ℕ):ℝ) ^ (3/2:ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h.k_half (by norm_num)) hc.le
    _ ≤ _ := hj _ _ hm

/-- Lemma 7.1 for a single prime: from the two modular estimates to
actual pullback data. -/
theorem Good.pullback (h : Good N p) (hp : p.Prime)
    (hc : 0 < c) (hj : ∀ K m : ℕ, LocalAdmissible K m → c*(K:ℝ)^(3/2:ℝ) ≤ m)
    (hE : (E.card:ℝ) ≤ R N ^ 4) (f : Jumps (ZMod p)) {a : ZMod p} (ha : a ≠ 0)
    (hf : f.loc = (insert 0 E).image (fun i : ℕ => (i:ℝ)))
    (hsq : discrepancy ((N:ℝ)^(4/5:ℝ)) (f.conv f) (fun _ => a) ≤ (N:ℝ)^(1/20:ℝ))
    (hd : discrepancy ((N:ℝ)^(4/5:ℝ)) (fun t => f.step (p*t))
      (fun t => -f.step t) ≤ (N:ℝ)^(1/20:ℝ)) :
    Nonempty (Pullback p E (B (κ c) N) (J N) (ε N)) := by
  let F := f.dilate h.Tpos
  have hcard : (F.loc.card:ℝ) ≤ R N ^ 4 + 1 := by
    have h1 : F.loc.card ≤ E.card + 1 := by
      refine (f.dilate_card h.Tpos).trans ?_
      rw [hf]
      exact card_image_le.trans (card_insert_le _ _)
    exact (show (F.loc.card:ℝ) ≤ E.card + 1 by exact_mod_cast h1).trans
      (add_le_add_left hE _)
  have h1 : 1 ≤ (p:ℝ) := by linarith [h.p5]
  have hD : discrepancy (10*(p:ℝ)^2) (fun t => F.step (p*t))
      (fun t => -F.step t) ≤ loss N p := f.dilate_discrepancy h.Tpos h.range_base hd
  have hC : discrepancy (10*(p:ℝ)^2) (F.conv F) (fun _ => a) ≤ loss N p :=
    f.dilate_square h.Tpos h.range_base hsq
  obtain ⟨A,hA⟩ := Jumps.safe_exists h.p5 h.widthpos hD (h.avoid_error hcard)
  let G := F.fundamental p A
  have hG : (G.loc.card:ℝ) ≤ R N ^ 4 + 1 :=
    (Nat.cast_le.mpr Jumps.fundamental_card).trans hcard
  have hm : G.loc.card ≤ K N p ^ 5 := by exact_mod_cast hG.trans h.K_fifth
  have hbase := (hA.square_error h.p5 h.widthpos hD hC (K N p)).trans (h.square_bound hcard)
  have hadm := (hA.pattern h1 h.widthpos).admissible_coarse hp h.hp ha hA.hA
    h.K_pos hm h.k_precision (show 16*k N p ≤ K N p by unfold k; omega) hbase
  refine ⟨⟨f,G,F.step A,F.step,A,T N p,width N p,hp,hA.hA,h.Tpos,h.widthpos,?_,?_,
    hA.clear h1 h.widthpos,h.transfer_width hG,h.active_count hc hj hadm,?_⟩⟩
  · intro z hz hz'
    rw [hf] at hz
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hz
    rcases mem_insert.mp hn with rfl|hn
    · simp at hz'
    · exact ⟨n,hn,rfl⟩
  · exact fun z hz => (Jumps.fundamental_step hz).symm
  · intro i
    have hi := Nat.le_of_lt_succ i.isLt
    unfold F
    simp only [Jumps.dilate_step]
    exact (f.pullback_discrepancy h.Tpos h1 (h.range_step hi) hd).trans_lt (h.pull_error hi)

end Transfer
open Transfer

/-- The full uniform family existence statement from the two named inputs. -/
theorem rows_of_local_and_primes {b : ℕ} {a : ℤ} {x : ℝ} (hb : 1 < b)
    (hx : x^2 = (a:ℝ)) (hj : LocalJumpBound) (hP : PrimeSupply b a) :
    SparseRows b x := by
  obtain ⟨c,hc,hjump⟩ := hj
  obtain ⟨α,hα,hsupply⟩ := hP
  apply rows_of_transfer
  intro M
  refine ⟨κ c,α,κ_pos hc,hα,?_⟩
  apply eventually_atTop.mp
  filter_upwards [ready_eventually,hsupply,modular_steps (B:=M) hb hx] with N hN hP hsteps
  intro d hd he hs
  obtain ⟨P,hP,hpr⟩ := hP
  have hR : ∀ p ∈ P, (p:ℝ) ≤ R N := by
    intro p hp
    exact (hpr p hp).2.2.1.trans (div_le_self (by linarith [hN.hr]) (by linarith [hN.hl]))
  refine ⟨P,hP,hR,?_⟩
  intro p hp
  obtain ⟨hp',hp5,hpR,hpb,hpa⟩ := hpr p hp
  let : Fact p.Prime := ⟨hp'⟩
  obtain ⟨ha,hf,hsq,hD⟩ := hsteps d hd he hs p hp5 hpR hpb hpa
  have hg : Good N p := ⟨hN,hp5,hR p hp⟩
  exact hg.pullback hp' hc hjump (by rwa [card_supportSet]) (signedStep p b N d)
    ha hf hsq hD

theorem signed_of_local_and_primes {b : ℕ} {a : ℤ} {x : ℝ} (hb : 1 < b)
    (hx : x^2 = (a:ℝ)) (hj : LocalJumpBound) (hP : PrimeSupply b a) :
    SignedBound b x :=
  signed_of_rows (rows_of_local_and_primes hb hx hj hP)

end DigitChanges
