import WikiPhysics.Basic

/-!
# Knudsen effect / thermal transpiration (אפקט קנודסן)

**No experimental axiom**: the free-molecular limit is derived from kinetic
theory; the transition curve in the article's figure is labelled illustrative.

Checks:
* `flux_form`: `(1/4)(p/kT)·√(8kT/πm) = p/√(2πmkT)` (squared form, to avoid
  sqrt manipulations: both sides squared agree);
* `balance_ratio`: `p₁/√T₁ = p₂/√T₂` ⟹ `p₁/p₂ = √T₁/√T₂`;
* `ln2_ratio`: `√(77/295) ∈ (0.510, 0.512)`;
* `lhe_ratio`: `√(4.2/295) ∈ (0.119, 0.120)`;
* `pump_ten_stages`: `(√2)^10 = 32`.
-/

namespace WikiPhysics.KnudsenEffect

theorem flux_form_sq (p k T m : ℝ) (hk : 0 < k) (hT : 0 < T) (hm : 0 < m) :
    (1 / 4 * (p / (k * T))) ^ 2 * (8 * k * T / (Real.pi * m)) = p ^ 2 / (2 * Real.pi * m * k * T) := by
  have hpi := Real.pi_pos
  field_simp; ring

theorem balance_ratio (p1 p2 T1 T2 : ℝ) (hT1 : 0 < T1) (hT2 : 0 < T2) (hp2 : p2 ≠ 0)
    (h : p1 / Real.sqrt T1 = p2 / Real.sqrt T2) : p1 / p2 = Real.sqrt T1 / Real.sqrt T2 := by
  have s1 : Real.sqrt T1 ≠ 0 := (Real.sqrt_pos.mpr hT1).ne'
  have s2 : Real.sqrt T2 ≠ 0 := (Real.sqrt_pos.mpr hT2).ne'
  field_simp at h ⊢; linarith

theorem sqrt_bounds_of_sq (x lo hi : ℝ) (hlo : 0 ≤ lo) (h1 : lo ^ 2 < x) (h2 : x < hi ^ 2) :
    lo < Real.sqrt x ∧ Real.sqrt x < hi := by
  have hx : 0 ≤ x := le_trans (sq_nonneg lo) h1.le
  have hhi : 0 ≤ hi := by nlinarith [sq_nonneg hi]
  constructor
  · have := Real.sqrt_lt_sqrt (sq_nonneg lo) h1; rwa [Real.sqrt_sq hlo] at this
  · have := Real.sqrt_lt_sqrt hx h2; rwa [Real.sqrt_sq hhi] at this

theorem ln2_ratio : 0.510 < Real.sqrt (77 / 295) ∧ Real.sqrt (77 / 295) < 0.512 :=
  sqrt_bounds_of_sq _ _ _ (by norm_num) (by norm_num) (by norm_num)

theorem lhe_ratio : 0.119 < Real.sqrt (4.2 / 295) ∧ Real.sqrt (4.2 / 295) < 0.120 :=
  sqrt_bounds_of_sq _ _ _ (by norm_num) (by norm_num) (by norm_num)

theorem pump_ten_stages : Real.sqrt 2 ^ 10 = 32 := by
  rw [show (10 : ℕ) = 2 * 5 by norm_num, pow_mul, Real.sq_sqrt (by norm_num)]; norm_num

end WikiPhysics.KnudsenEffect
