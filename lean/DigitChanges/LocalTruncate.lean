import DigitChanges.LocalCluster

/-! Finite jump model for an antiperiodic pattern on the observed range. -/

noncomputable section
namespace DigitChanges.Jumps
variable {R : Type*} [CommRing R]

/-- The exponent indices possibly meeting the cutoff window. -/
def tiles (K : ℕ) := Finset.Ico (-2 * (K : ℤ) - 1) 4

theorem card_tiles (K : ℕ) : (tiles K).card = 2*K + 5 := by
  rw [tiles, Int.card_Ico]
  omega

def cut (p : ℝ) (K : ℕ) := 1 / p^(2*K)

def alt (j : ℤ) : R := if Even j then 1 else -1

theorem alt_succ (j : ℤ) : (alt (j+1) : R) = -alt j := by
  unfold alt
  by_cases h : Even j <;> simp [h]

/-- Store all jumps to the left of the cutoff at that cutoff and combine equal weights. -/
def truncated (F : Jumps R) (p : ℝ) (K : ℕ) (v : R) : Jumps R :=
  collect (Finset.insertNone ((tiles K) ×ˢ F.loc))
    (fun o => match o with
      | none => cut p K
      | some (i,x) => max (cut p K) (p^i*x))
    (fun o => match o with
      | none => alt (-2 * (K : ℤ) - 1) * v
      | some (i,x) => alt i * F.weight x)
    (by
      have h : 0 ≤ cut p K := by
        rw [cut, mul_comm 2 K, pow_mul]
        positivity
      intro o _
      cases o with
      | none => exact h
      | some z => exact h.trans (le_max_left _ _))

theorem truncated_card (F : Jumps R) (p : ℝ) (K : ℕ) (v : R) :
    (F.truncated p K v).loc.card ≤ (2*K+5)*F.loc.card+1 := by
  unfold truncated
  apply card_collect.trans
  rw [Finset.card_insertNone, Finset.card_product, card_tiles]

theorem truncated_step (F : Jumps R) {p t : ℝ} (hp : 0 < p) {K : ℕ}
    (v : R) (ht : cut p K ≤ t) :
    (F.truncated p K v).step t = alt (-2 * (K : ℤ) - 1) * v +
      ∑ i ∈ tiles K, alt i * F.step (t / p^i) := by
  rw [truncated, step_collect, Finset.sum_insertNone, Finset.sum_product]
  simp only [max_le_iff, ht, true_and]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro i hi
  simp only [step, Finset.mul_sum, mul_ite, mul_zero, le_div_iff₀' (show 0 < p^i by positivity)]

theorem truncated_zero (F : Jumps R) {p t : ℝ} {K : ℕ} (v : R) (ht : t < cut p K) :
    (F.truncated p K v).step t = 0 := by
  rw [truncated, step_collect, Finset.sum_insertNone, Finset.sum_product]
  simp [ht.not_ge]

/-- A pattern is the list of jumps inside one open fundamental interval, plus
the value v on its left boundary. The balance condition matches the adjacent tiles. -/
structure Pattern (F : Jumps R) (p A : ℝ) (v : R) : Prop where
  interior : ∀ x ∈ F.loc, A < x ∧ x < p*A
  balance : v + F.total = -v

theorem Pattern.coarsen {F : Jumps R} {p A : ℝ} {v : R} (h : F.Pattern p A v) (δ : ℝ) :
    (F.coarsen δ).Pattern p A v where
  interior x hx := h.interior x (F.coarsen_sub δ hx)
  balance := by rw [coarsen_total, h.balance]

theorem telescope_int (f : ℤ → R) {a b : ℤ} (h : a ≤ b) :
    ∑ i ∈ Finset.Ico a b, (f (i+1) - f i) = f b - f a := by
  have h₁ : insert a (Finset.Ico (a+1) (b+1)) = insert b (Finset.Ico a b) := by
    ext i
    simp only [Finset.mem_insert, Finset.mem_Ico]
    omega
  have h₂ : a ∉ Finset.Ico (a+1) (b+1) := by simp
  have h₃ : b ∉ Finset.Ico a b := by simp
  have he := congrArg (fun s : Finset ℤ => ∑ i ∈ s, f i) h₁
  rw [Finset.sum_insert h₂, Finset.sum_insert h₃] at he
  rw [Finset.sum_sub_distrib, Finset.sum_Ico_add' f a b 1]
  exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm, he, add_comm])

/-- The step on one tile is exactly the fundamental step, up to sign. -/
theorem Pattern.on_tile {F : Jumps R} {p A : ℝ} {v : R} (h : F.Pattern p A v)
    (hp : 1 < p) (hA : 0 < A) {K : ℕ} {j : ℤ} (hj : j ∈ tiles K)
    {t : ℝ} (ht : cut p K ≤ t) (htj : t ∈ Set.Ico (p^j*A) (p^(j+1)*A)) :
    (F.truncated p K v).step t = alt j * (v + F.step (t / p^j)) := by
  have hp1 := hp.le
  have hp0 : 0 < p := by linarith
  let a := -2 * (K : ℤ) - 1
  have haj : a ≤ j := (Finset.mem_Ico.mp hj).1
  have hjb : j < 4 := (Finset.mem_Ico.mp hj).2
  let g (i : ℤ) := alt i * F.step (t / p^i)
  have hbefore : ∀ i ∈ Finset.Ico a j, g i = alt (i+1) * v - alt i * v := by
    intro i hi
    have hij : i+1 ≤ j := by have := (Finset.mem_Ico.mp hi).2; omega
    have he : F.step (t / p^i) = F.total := by
      refine Finset.sum_congr rfl ?_
      intro x hx
      refine ite_eq_left ((le_div_iff₀' (by positivity : 0 < p^i)).mpr ?_)
      calc
        p^i*x ≤ p^i*(p*A) := by gcongr; exact (h.interior x hx).2.le
        _ = p^(i+1)*A := by rw [zpow_add_one₀ hp0.ne', mul_assoc]
        _ ≤ p^j*A := by gcongr
        _ ≤ t := htj.1
    have hb : F.total = -v - v := (eq_sub_iff_add_eq.mpr ((add_comm _ _).trans h.balance))
    unfold g
    rw [he, hb, alt_succ]
    ring
  have hafter : ∀ i ∈ tiles K, i ∉ insert j (Finset.Ico a j) → g i = 0 := by
    intro i hi hne
    have hji : j+1 ≤ i := by
      have hai : a ≤ i := (Finset.mem_Ico.mp hi).1
      simp only [Finset.mem_insert,Finset.mem_Ico] at hne
      omega
    have he : F.step (t / p^i) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro x hx
      refine ite_eq_right (not_le.mpr ((div_lt_iff₀' (by positivity : 0 < p^i)).mpr ?_))
      calc
        t < p^(j+1)*A := htj.2
        _ ≤ p^i*A := by gcongr
        _ < p^i*x := by gcongr; exact (h.interior x hx).1
    unfold g
    rw [he, mul_zero]
  have hsub : insert j (Finset.Ico a j) ⊆ tiles K := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_Ico] at hi
    change i ∈ Finset.Ico a 4
    rw [Finset.mem_Ico]
    omega
  rw [truncated_step F hp0 v ht]
  change alt a * v + ∑ i ∈ tiles K, g i = _
  rw [← Finset.sum_subset hsub hafter, Finset.sum_insert (by simp),
    Finset.sum_congr rfl hbefore, telescope_int (fun i => alt i * v) haj]
  dsimp [g]
  ring

end DigitChanges.Jumps
