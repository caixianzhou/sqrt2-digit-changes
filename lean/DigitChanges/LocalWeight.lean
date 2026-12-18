import DigitChanges.LocalShadow

/-! A surviving candidate edge has nonzero cluster mass. -/

noncomputable section
namespace DigitChanges.Jumps
variable {R : Type*} {F : Jumps R} {x y c η θ : ℝ}

theorem scaled_block_near (hx : x ∈ F.loc)
    (hθ : 0 < θ) (hη : 0 < η) (hc : |θ*x-c| < η/10000)
    (hgap : ∀ z ∈ F.loc, |θ*z-c| ≤ 1000*η → |θ*z-c| < η/1000)
    (hy : y ∈ F.block (η/100/θ) x) : |θ*y-c| < η/1000 := by
  obtain ⟨hy',he⟩ := F.mem_block.mp hy
  apply hgap _ hy'
  by_contra! hn
  rw [abs_lt] at hc
  have cross (a b t : ℝ) (ha : a ∈ F.loc) (hb : b ∈ F.loc)
      (heq : F.anchor (η/100/θ) a = F.anchor (η/100/θ) b)
      (hl : θ*a ≤ t) (hu : t < θ*b) :
      ∃ u ∈ F.loc, t-η/100 < θ*u ∧ θ*u ≤ t := by
    obtain ⟨u,hu,v,_,hu',hv',hle⟩ := F.block_cross ha hb heq
      ((le_div_iff₀' hθ).mpr hl) ((div_lt_iff₀' hθ).mpr hu)
    have hh := mul_le_mul_of_nonneg_left hle hθ.le
    rw [mul_add,mul_div_cancel₀ _ hθ.ne'] at hh
    exact ⟨u,hu,by linarith [(div_lt_iff₀' hθ).mp hv'],(le_div_iff₀' hθ).mp hu'⟩
  rcases lt_abs.mp hn with h|h
  · obtain ⟨u,hu,hl,hv⟩ := cross x y (c+η) hx hy' he.symm (by linarith) (by linarith)
    have hh := hgap _ hu (abs_le.mpr ⟨by linarith,by linarith⟩)
    exact (abs_lt.mp hh).2.not_ge (by linarith)
  · obtain ⟨u,hu,hl,hv⟩ := cross y x (c-η) hy' hx he (by linarith) (by linarith)
    have hh := hgap _ hu (abs_le.mpr ⟨by linarith,by linarith⟩)
    exact (abs_lt.mp hh).1.not_ge (by linarith)

theorem scaled_near_block (hx : x ∈ F.loc) (hy : y ∈ F.loc)
    (hθ : 0 < θ) (hη : 0 < η) (hc : |θ*x-c| < η/10000)
    (hyc : |θ*y-c| < η/1000) : y ∈ F.block (η/100/θ) x := by
  refine F.mem_block.mpr ⟨hy,F.anchor_eq_of_near hy hx ?_⟩
  rw [le_div_iff₀' hθ, ← abs_of_pos hθ, ← abs_mul]
  rw [abs_lt] at hc hyc
  exact abs_le.mpr ⟨by linarith,by linarith⟩

variable [CommRing R] [NoZeroDivisors R] {p A : ℝ} {v : R} {K : ℕ}

theorem Pattern.edge_mass (h : F.Pattern p A v)
    (hp : 1 < p) (hA : 0 < A) {j : ℤ} (hj : j ∈ tiles K)
    (hcut : cut p K ≤ p^j*A) (hη : 0 < η) (hx : x ∈ F.loc)
    (hc : |p^j*x-c| < η/10000)
    (hgap : ∀ t ∈ F.shadow p K, |t-c| ≤ 1000*η → |t-c| < η/1000)
    (hxl : A+η/100/(p^j) ≤ x) (hxu : x+η/100/(p^j) ≤ p*A)
    (hrep : F.anchor (η/100/(p^j)) x ∈ (F.coarsen (η/100/(p^j))).loc) :
    (F.truncated p K v).mass (fun t => |t-c| < η/1000) ≠ 0 := by
  have hp0 : 0 < p := by linarith
  have hθ : 0 < p^j := by positivity
  let ε := η/100/(p^j)
  have hscaled (y : ℝ) (hy : y ∈ F.loc) : |p^j*y-c| ≤ 1000*η → |p^j*y-c| < η/1000 :=
    hgap _ (shadow_mem hy hj
      (hcut.trans (mul_le_mul_of_nonneg_left (h.interior _ hy).1.le hθ.le)))
  have hmass : (F.truncated p K v).mass (fun t => |t-c| < η/1000) =
      (F.truncated p K v).mass (fun t => ∃ y ∈ F.block ε x, t = p^j*y) := by
    apply mass_congr
    intro t ht
    constructor
    · intro htc
      let y := t / p^j
      have he : t = p^j*y := (mul_div_cancel₀ t hθ.ne').symm
      have hy : A < y ∧ y < p*A := by
        have hh := abs_lt.mp hc
        have hh' := abs_lt.mp htc
        have hl := mul_le_mul_of_nonneg_left hxl hθ.le
        have hu := mul_le_mul_of_nonneg_left hxu hθ.le
        rw [mul_add,mul_div_cancel₀ _ hθ.ne'] at hl hu
        exact ⟨(lt_div_iff₀' hθ).mpr (by linarith),(div_lt_iff₀' hθ).mpr (by linarith)⟩
      have hct : cut p K < p^j*y :=
        hcut.trans_lt (mul_lt_mul_of_pos_left hy.1 hθ)
      have hmem := h.on_orbit hp hA (he ▸ ht) hct hy
      exact ⟨y,scaled_near_block hx hmem hθ hη hc (he ▸ htc),he⟩
    · rintro ⟨y,hy,rfl⟩
      exact scaled_block_near hx hθ hη hc hscaled hy
  rw [hmass,h.scaled_mass hp hA hj hcut (s := F.block ε x) (Finset.filter_subset ..)]
  have hwt : ∑ y ∈ F.block ε x, F.weight y ≠ 0 := (mem_collect.mp hrep).2
  have : Nontrivial R := ⟨_,_,hwt⟩
  exact mul_ne_zero (by unfold alt; split <;> simp) hwt

end DigitChanges.Jumps
