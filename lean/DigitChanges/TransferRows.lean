import DigitChanges.TransferSpan
import DigitChanges.LocalTruncate
import DigitChanges.PathReduction

/-!
The final transfer from active clusters to actual nonzero indices. The
pullback error is used only through the existence of two agreement points
on the intervals flanking each active cluster.
-/
noncomputable section
namespace DigitChanges
open Finset

theorem Jumps.exists_jump {R : Type*} [CommRing R] {f : Jumps R} {a b : ℝ}
    (hab : a < b) (hne : f.step b ≠ f.step a) :
    ∃ z ∈ f.loc, a < z ∧ z ≤ b := by
  by_contra! hn
  apply hne
  apply sum_congr rfl
  intro z hz
  by_cases h : z ≤ a
  · simp [h,h.trans hab.le]
  · simp [h,(hn z hz (lt_of_not_ge h)).not_ge]

/-- One prime's data on the fundamental interval. Here T is the
initial dilation, δ the clustering threshold and G the comparison signal. -/
structure Pullback (p : ℕ) (E : Finset ℕ) (B J : ℕ) (ε : ℝ) where
  f : Jumps (ZMod p)
  F : Jumps (ZMod p)
  v : ZMod p
  G : ℝ → ZMod p
  A : ℝ
  T : ℝ
  δ : ℝ
  hp : p.Prime
  hA : A ∈ Set.Icc (1:ℝ) 2
  hT : 0 < T
  hδ : 0 < δ
  support : ∀ z ∈ f.loc, 0 < z → ∃ n ∈ E, (n:ℝ) = z
  tile : ∀ z ∈ Set.Ico A (p*A), G z = v + F.step z
  clear : ∀ z ∈ F.loc, A + δ ≤ z ∧ z + δ ≤ p*A
  width : ((F.loc.card:ℝ) + 1) * δ ≤ ε
  count : B ≤ (F.coarsen δ).loc.card
  agree : ∀ i : Fin (J+1), discrepancy (2*p)
    (fun t => f.step (T*(p:ℝ)^i.val*t)) (fun t => Jumps.alt i.val * G t) < δ/3

namespace Pullback
variable {p B J : ℕ} {E : Finset ℕ} {ε : ℝ} (S : Pullback p E B J ε)

def factor (i : Fin (J+1)) := S.T*(p:ℝ)^i.val

theorem factor_pos (i : Fin (J+1)) : 0 < S.factor i := by
  have := S.hp.pos
  exact mul_pos S.hT (by positivity)

theorem inside {x : ℝ} (hx : x ∈ (S.F.coarsen S.δ).loc) :
    S.A ≤ x - S.δ/3 ∧ S.F.endOf S.δ x + S.δ/3 < p*S.A := by
  have hl := (S.clear x (S.F.coarsen_sub S.δ hx)).1
  have hr := (S.clear _ (Jumps.endOf_spec hx).1).2
  constructor <;> linarith [S.hδ]

/-- This is the enlarged span in the paper, in the original index scale. -/
def hits (x : ℝ) (i : Fin (J+1)) (n : ℕ) : Prop :=
  S.factor i * (x - S.δ/3) < n ∧ (n:ℝ) < S.factor i * (S.F.endOf S.δ x + S.δ/3)

/-- A nonzero jump of the comparison signal forces some original index
inside the enlarged span at every requested dilation. -/
theorem hit_exists {x : ℝ} (hx : x ∈ (S.F.coarsen S.δ).loc) (i : Fin (J+1)) :
    ∃ n ∈ E, S.hits x i n := by
  have h0 := S.hA.1
  have hA0 : 0 < S.A := by linarith
  have hp : (p:ℝ)*S.A ≤ 2*p := by
    rw [mul_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left S.hA.2 (Nat.cast_nonneg p)
  have hδ := S.hδ
  have ⟨hl,hr⟩ := S.inside hx
  have he := (Jumps.endOf_spec hx).2.2.1
  obtain ⟨a,ha,hfa⟩ := exists_agree
    (f:=fun t => S.f.step (S.factor i*t)) (g:=fun t => Jumps.alt i.val * S.G t)
    (show 0 ≤ x - S.δ/3 by linarith)
    (show x ≤ 2*p by linarith)
    (by unfold factor; linarith only [S.agree i])
  obtain ⟨b,hb,hfb⟩ := exists_agree
    (f:=fun t => S.f.step (S.factor i*t)) (g:=fun t => Jumps.alt i.val * S.G t)
    (show 0 ≤ S.F.endOf S.δ x by linarith)
    (show S.F.endOf S.δ x + S.δ/3 ≤ 2*p by linarith)
    (by unfold factor; linarith only [S.agree i])
  have ha' : a ∈ Set.Ico S.A (p*S.A) :=
    ⟨hl.trans ha.1.le,by linarith [ha.2]⟩
  have hb' : b ∈ Set.Ico S.A (p*S.A) := ⟨by linarith [hb.1],hb.2.trans hr⟩
  have hd : S.f.step (S.factor i*b) ≠ S.f.step (S.factor i*a) := by
    rw [hfb,hfa,S.tile b hb',S.tile a ha']
    have hd' : S.v + S.F.step b ≠ S.v + S.F.step a :=
      fun h => Jumps.active_change hx ha hb (add_left_cancel h)
    unfold Jumps.alt
    split <;> simpa using hd'
  have hf := S.factor_pos i
  obtain ⟨z,hz,haz,hzb⟩ := Jumps.exists_jump
    (mul_lt_mul_of_pos_left (ha.2.trans (he.trans_lt hb.1)) hf) hd
  have hz0 := (mul_pos hf (hA0.trans_le ha'.1)).trans haz
  obtain ⟨n,hn,rfl⟩ := S.support z hz hz0
  exact ⟨n,hn,(mul_lt_mul_of_pos_left ha.1 hf).trans haz,
    hzb.trans_lt (mul_lt_mul_of_pos_left hb.2 hf)⟩

theorem hit_tile {x : ℝ} {i : Fin (J+1)} {n : ℕ}
    (hx : x ∈ (S.F.coarsen S.δ).loc) (hn : S.hits x i n) :
    S.factor i * S.A < n ∧ (n:ℝ) < S.T * (p:ℝ)^(i.val+1) * S.A := by
  have hf := S.factor_pos i
  have hi := S.inside hx
  refine ⟨(mul_le_mul_of_nonneg_left hi.1 hf.le).trans_lt hn.1,?_⟩
  have h := hn.2.trans (mul_lt_mul_of_pos_left hi.2 hf)
  unfold factor at h
  convert h using 1
  ring

theorem hit_order {x y : ℝ} {i j : Fin (J+1)} {n m : ℕ}
    (hx : x ∈ (S.F.coarsen S.δ).loc) (hy : y ∈ (S.F.coarsen S.δ).loc)
    (hn : S.hits x i n) (hm : S.hits y j m) (hij : i < j) : n < m := by
  have hp : 1 ≤ (p:ℝ) := by exact_mod_cast S.hp.one_le
  have hT := S.hT
  have hA : 0 < S.A := zero_lt_one.trans_le S.hA.1
  have h1 := (S.hit_tile hx hn).2
  have h2 := (S.hit_tile hy hm).1
  have h3 : S.T * (p:ℝ)^(i.val+1) * S.A ≤ S.factor j * S.A :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hp (show i.val+1 ≤ j.val from hij)) hT.le) hA.le
  exact_mod_cast h1.trans (h3.trans_lt h2)

theorem hit_strict {x y : ℝ} {i : Fin (J+1)} {n m : ℕ}
    (hx : x ∈ (S.F.coarsen S.δ).loc) (hy : y ∈ (S.F.coarsen S.δ).loc)
    (hn : S.hits x i n) (hm : S.hits y i m) (hxy : x < y) : n < m := by
  have h1 : S.F.endOf S.δ x + S.δ/3 < y - S.δ/3 := by
    linarith [Jumps.endOf_sep hx hy hxy,S.hδ]
  have hl := hn.2.trans (mul_lt_mul_of_pos_left h1 (S.factor_pos i))
  exact_mod_cast hl.trans hm.1

theorem hit_unique {x y : ℝ} {i j : Fin (J+1)} {n : ℕ}
    (hx : x ∈ (S.F.coarsen S.δ).loc) (hy : y ∈ (S.F.coarsen S.δ).loc)
    (hn : S.hits x i n) (hm : S.hits y j n) : x = y ∧ i = j := by
  rcases lt_trichotomy i j with h|rfl|h
  · exact (lt_irrefl n (S.hit_order hx hy hn hm h)).elim
  · refine ⟨?_,rfl⟩
    rcases lt_trichotomy x y with h|h|h
    · exact (lt_irrefl n (S.hit_strict hx hy hn hm h)).elim
    · exact h
    · exact (lt_irrefl n (S.hit_strict hy hx hm hn h)).elim
  · exact (lt_irrefl n (S.hit_order hy hx hm hn h)).elim

theorem x_ge_one {x : ℝ} (hx : x ∈ (S.F.coarsen S.δ).loc) : 1 ≤ x := by
  linarith [(S.inside hx).1,S.hδ,S.hA.1]

theorem hit_error {x : ℝ} {i : Fin (J+1)} {n : ℕ}
    (hx : x ∈ (S.F.coarsen S.δ).loc) (hn : S.hits x i n) :
    |(n:ℝ) / (S.factor i * x) - 1| ≤ ε := by
  have hf := S.factor_pos i
  have hx' := S.x_ge_one hx
  have hδ := S.hδ
  have hcard : 0 ≤ (S.F.loc.card:ℝ) := Nat.cast_nonneg _
  have hε : 0 ≤ ε := le_trans (by positivity) S.width
  have hε' := S.width.trans (le_mul_of_one_le_right hε hx')
  have hx0 := zero_lt_one.trans_le hx'
  apply abs_le.mpr
  constructor
  · rw [le_sub_iff_add_le,le_div_iff₀ (by positivity)]
    have hl : (-ε + 1) * x ≤ x - S.δ/3 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_left hl hf.le,hn.1]
  · rw [sub_le_iff_le_add,div_le_iff₀ (by positivity)]
    have hspan := Jumps.endOf_span hδ.le hx
    have hu : S.F.endOf S.δ x + S.δ/3 ≤ (ε + 1) * x := by linarith
    linarith only [mul_le_mul_of_nonneg_left hu hf.le,hn.2]

end Pullback

/-- Select B distinct active anchors for each prime. The first column
and the remaining J columns are all original integer indices. -/
theorem rows_of_pullbacks {P E : Finset ℕ} {B J : ℕ} {ε : ℝ}
    (h : ∀ p ∈ P, Nonempty (Pullback p E B J ε)) :
    Nonempty (GeometricRows P E B J ε) := by
  classical
  let S := fun p hp => Classical.choice (h p hp)
  have hemb : ∀ p, ∀ hp : p ∈ P,
      Nonempty (Fin B ↪ ↥(((S p hp).F.coarsen (S p hp).δ).loc)) := by
    intro p hp
    apply Function.Embedding.nonempty_of_card_le
    simpa using (S p hp).count
  let emb := fun p hp => Classical.choice (hemb p hp)
  let x := fun p hp b => (emb p hp b).val
  have hx : ∀ p, ∀ hp : p ∈ P, ∀ b, x p hp b ∈ ((S p hp).F.coarsen (S p hp).δ).loc :=
    fun p hp b => (emb p hp b).property
  have hex : ∀ p, ∀ hp : p ∈ P, ∀ b i, ∃ n ∈ E, (S p hp).hits (x p hp b) i n :=
    fun p hp b i => (S p hp).hit_exists (hx p hp b) i
  choose! n hn hhit using hex
  let τ := fun p b => if hp : p ∈ P then (S p hp).T * x p hp b else 0
  let δ := fun p b (i : Fin (J+1)) => (n p b i:ℝ) / (τ p b * (p:ℝ)^i.val) - 1
  have ht : ∀ p ∈ P, ∀ b, 0 < τ p b := by
    intro p hp b
    dsimp [τ]
    rw [dite_eq_left hp]
    exact mul_pos (S p hp).hT (zero_lt_one.trans_le ((S p hp).x_ge_one (hx p hp b)))
  refine ⟨⟨n,τ,δ,fun p hp => (S p hp).hp,ht,?_,?_,hn,?_⟩⟩
  · intro p hp b i
    dsimp only [δ,τ]
    rw [dite_eq_left hp, mul_right_comm]
    exact (S p hp).hit_error (hx p hp b) (hhit p hp b i)
  · intro p hp b i
    have hp' := (S p hp).hp.pos
    have ht' := ht p hp b
    dsimp only [δ]
    field_simp
    ring
  · intro p hp b i b' i' hne
    have hm := hhit p hp b' i'
    rw [← hne] at hm
    obtain ⟨hb,hi⟩ := (S p hp).hit_unique (hx p hp b) (hx p hp b') (hhit p hp b i) hm
    exact ⟨(emb p hp).injective (Subtype.ext hb),hi⟩

open PathScale

/-- Uniform pullback data suffice in the small-support regime. -/
theorem rows_of_transfer {b : ℕ} {ξ : ℝ}
    (h : ∀ M : ℕ, ∃ κ α : ℝ, 0 < κ ∧ 0 < α ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ d : ℕ → ℤ,
      (∀ i, |d i| ≤ (M : ℤ)) →
      (d 0 : ℝ) + (∑' i : ℕ, (d (i+1) : ℝ) * ((b : ℝ)^(i+1))⁻¹) = ξ →
      (supportSize d N : ℝ) ≤ R N ^ 4 →
      ∃ P : Finset ℕ, α * R N / (L N)^2 ≤ (P.card:ℝ) ∧
        (∀ p ∈ P, (p:ℝ) ≤ R N) ∧
        ∀ p ∈ P, Nonempty (Pullback p (supportSet d N) (B κ N) (J N) (ε N))) :
    SparseRows b ξ := by
  intro M
  obtain ⟨κ,α,hκ,hα,N₀,hN⟩ := h M
  refine ⟨κ,α,hκ,hα,N₀,?_⟩
  intro N hn d hd he hs
  obtain ⟨P,hP,hp,ht⟩ := hN N hn d hd he hs
  exact ⟨P,hP,hp,rows_of_pullbacks ht⟩

end DigitChanges
