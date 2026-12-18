import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-! An elementary prime supply for the radicand 2. The two cutoffs X and X/5
produce a useful nonnegative kernel when X/d is smaller than 15. -/
noncomputable section
namespace DigitChanges.PrimeTwo
open Finset Chebyshev
open scoped ArithmeticFunction

def ch (n : ℕ) : ℝ := (ZMod.χ₈ n : ℤ)

def partialInt (n : ℕ) : ℤ :=
  if n%8 = 1 ∨ n%8 = 2 then 1 else if n%8 = 5 ∨ n%8 = 6 then -1 else 0

def partialSum (n : ℕ) : ℝ := (partialInt n : ℝ)

theorem ch_mul (m n : ℕ) : ch (m*n) = ch m * ch n := by
  simp [ch,map_mul]

theorem ch_bounds (n : ℕ) : -1 ≤ ch n ∧ ch n ≤ 1 := by
  rw [ch,ZMod.χ₈_nat_eq_if_mod_eight]
  split_ifs <;> norm_num

theorem partial_bounds (n : ℕ) : -1 ≤ partialSum n ∧ partialSum n ≤ 1 := by
  rw [partialSum,partialInt]
  split_ifs <;> norm_num

@[simp] theorem partial_zero : partialSum 0 = 0 := by norm_num [partialSum,partialInt]

theorem partial_succ (n : ℕ) : partialSum (n+1) = partialSum n + ch (n+1) := by
  unfold partialSum ch
  rw [ZMod.χ₈_nat_eq_if_mod_eight]
  rw [← Int.cast_add]
  congr 1
  unfold partialInt
  split_ifs <;> omega

def weighted (X n : ℕ) : ℝ :=
  ∑ d ∈ Ioc 0 X, ch d * Λ d * partialSum (n/d)

theorem weighted_step {X n : ℕ} (hx : n+1 ≤ X) :
    weighted X (n+1) - weighted X n = ch (n+1) * Real.log (n+1 : ℕ) := by
  have hdiv : (Ioc 0 X).filter (fun d => d ∣ n+1) = (n+1).divisors := by
    ext d
    simp only [mem_filter,mem_Ioc,Nat.mem_divisors]
    exact ⟨fun h => ⟨h.2,by omega⟩, fun h =>
      ⟨⟨Nat.pos_of_dvd_of_pos h.1 (by omega),(Nat.le_of_dvd (by omega) h.1).trans hx⟩,h.1⟩⟩
  rw [weighted,weighted,← sum_sub_distrib,← ArithmeticFunction.vonMangoldt_sum,
    ← hdiv,mul_sum,sum_filter]
  refine sum_congr rfl ?_
  intro d hd
  by_cases h : d ∣ n+1
  · have he : d * (n/d+1) = n+1 := by
      rw [← Nat.succ_div_of_dvd h,Nat.mul_div_cancel' h]
    rw [ite_eq_left h,Nat.succ_div_of_dvd h,partial_succ,← mul_sub,add_sub_cancel_left]
    have hm := ch_mul d (n/d+1)
    rw [he] at hm
    rw [hm]
    ring
  · rw [ite_eq_right h,Nat.succ_div_of_not_dvd h,sub_self]

theorem weighted_bound {X n : ℕ} (hx : n ≤ X) :
    weighted X n ≤ (partialSum n + 1) * Real.log n := by
  induction n with
  | zero => simp [weighted]
  | succ n ih =>
    have he := weighted_step hx
    have hle : Real.log n ≤ Real.log (n+1:ℕ) := by
      rcases n.eq_zero_or_pos with hn|hn
      · simp [hn]
      exact Real.log_le_log (by positivity) (by norm_cast; omega)
    have hp := mul_le_mul_of_nonneg_left hle
      (show 0 ≤ partialSum n + 1 by linarith [(partial_bounds n).1])
    rw [partial_succ]
    linarith only [he,ih (by omega),hp]

def kernel (m : ℕ) : ℝ := partialSum m + partialSum (m/5)

theorem kernel_bounds (m : ℕ) : -2 ≤ kernel m ∧ kernel m ≤ 2 := by
  unfold kernel
  constructor <;> linarith [partial_bounds m,partial_bounds (m/5)]

theorem kernel_small {m : ℕ} (hm : 1 ≤ m) (hl : m < 3) : kernel m = 1 := by
  interval_cases m <;> norm_num [kernel,partialSum,partialInt]

theorem kernel_middle {m : ℕ} (hm : 3 ≤ m) (hl : m < 15) : 0 ≤ kernel m := by
  interval_cases m <;> norm_num [kernel,partialSum,partialInt]

theorem weighted_two (X : ℕ) : (∑ d ∈ Ioc 0 X, ch d * Λ d * kernel (X/d)) ≤
    4 * Real.log X := by
  have he : (∑ d ∈ Ioc 0 X, ch d * Λ d * kernel (X/d)) =
      weighted X X + weighted X (X/5) := by
    rw [weighted,weighted,← sum_add_distrib]
    refine sum_congr rfl ?_
    intro d _
    rw [kernel,mul_add,Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,mul_comm d]
  have hlog : 0 ≤ Real.log X := Real.log_natCast_nonneg X
  have hlog' : 0 ≤ Real.log (X/5:ℕ) := Real.log_natCast_nonneg _
  have hl : Real.log (X/5:ℕ) ≤ Real.log X := by
    rcases (X/5).eq_zero_or_pos with hh|hh
    · simpa [hh] using hlog
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.div_le_self X 5)
  have hw : weighted X X ≤ 2 * Real.log X :=
    (weighted_bound le_rfl).trans (mul_le_mul_of_nonneg_right (by linarith [partial_bounds X]) hlog)
  have hw' : weighted X (X/5) ≤ 2 * Real.log X :=
    (weighted_bound (Nat.div_le_self _ _)).trans
      (mul_le_mul (by linarith [partial_bounds (X/5)]) hl hlog' (by norm_num))
  linarith only [he,hw,hw']

end DigitChanges.PrimeTwo
