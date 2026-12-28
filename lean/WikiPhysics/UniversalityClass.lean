import WikiPhysics.Basic

/-!
# Universality class (מחלקת אוניברסליות)

Exact statements:
* `fixed_points`: the majority rule `p' = p³ + 3p²(1-p)` has the fixed points 0, 1/2, 1; `slope`: the derivative at 1/2 is 3/2;
  `nu_bounds`: `ν = ln √3 / ln 1.5` lies between 1.35 and 1.36, within 2 % of the exact 4/3;
* `cumulant`: the weight of the fourth cumulant after summing `b` variables; `critical_dimensions`; `kpz`.

Experiment (axioms, published errors):
* `bF`: liquid–vapour, 0.324 ± 0.002, `bM`: uniaxial magnet, 0.325 ± 0.002 (table in Campostrini et al. 1999);
  `bF2`: another liquid–vapour value, 0.341 ± 0.002, `growth`: 0.336 ± 0.011 (Takeuchi and Sano 2010).
* `mean_field_outside_error_bar`; `ising_within_error_bar` (magnet); `ising_close` (fluid: the calculated value is just
  outside the bar, by less than 0.001); `fluids_disagree`: the two fluid values exclude each other;
* `kpz_within_error_bar`, `linear_growth_outside_error_bar` (1/4).
-/

namespace WikiPhysics.UniversalityClass

noncomputable section

def maj (p : ℝ) : ℝ := p ^ 3 + 3 * p ^ 2 * (1 - p)

theorem fixed_points (p : ℝ) : maj p = p ↔ p = 0 ∨ p = 1 / 2 ∨ p = 1 := by
  have h : maj p - p = -(p * (2 * p - 1) * (p - 1)) := by unfold maj; ring
  constructor
  · intro e
    have h0 : p * (2 * p - 1) * (p - 1) = 0 := by linarith
    rcases mul_eq_zero.mp h0 with h1 | h1
    · rcases mul_eq_zero.mp h1 with h2 | h2
      · exact Or.inl h2
      · right; left; linarith
    · right; right; linarith
  · rintro (rfl | rfl | rfl) <;> unfold maj <;> norm_num

theorem expand (x : ℝ) : maj (1 / 2 + x) - 1 / 2 = 3 / 2 * x - 2 * x ^ 3 := by unfold maj; ring

def nu : ℝ := Real.log 3 / 2 / Real.log (3 / 2)

theorem nu_bounds : (1.35 : ℝ) < nu ∧ nu < (1.36 : ℝ) := by
  have hp : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  -- 1.35 = 27/20 : (3/2)^54 < 3^20 ; 1.36 = 34/25 : 3^25 < (3/2)^68
  have a : 54 * Real.log (3 / 2) < 20 * Real.log 3 := by
    have e1 : 54 * Real.log (3 / 2) = Real.log ((3 / 2 : ℝ) ^ 54) := by rw [Real.log_pow]; norm_num
    have e2 : 20 * Real.log 3 = Real.log ((3 : ℝ) ^ 20) := by rw [Real.log_pow]; norm_num
    rw [e1, e2]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have b : 25 * Real.log 3 < 68 * Real.log (3 / 2) := by
    have e1 : 68 * Real.log (3 / 2) = Real.log ((3 / 2 : ℝ) ^ 68) := by rw [Real.log_pow]; norm_num
    have e2 : 25 * Real.log 3 = Real.log ((3 : ℝ) ^ 25) := by rw [Real.log_pow]; norm_num
    rw [e1, e2]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  unfold nu
  constructor
  · rw [lt_div_iff₀ hp]; linarith
  · rw [div_lt_iff₀ hp]; linarith

/-- fourth cumulant over squared variance after summing `b` independent copies -/
theorem cumulant (b k4 k2 : ℝ) (hb : b ≠ 0) (h : k2 ≠ 0) : b * k4 / (b * k2) ^ 2 = k4 / k2 ^ 2 / b := by
  field_simp

theorem critical_dimensions (d : ℝ) : (2 * (1 / 2) = 1 / 2 * (d - 2) ↔ d = 4) ∧ (2 * 1 = 1 / 2 * (d - 2) ↔ d = 6) := by
  constructor <;> constructor <;> intro h <;> linarith

theorem kpz (a z : ℝ) (ha : a = 1 / 2) (hz : a + z = 2) : a / z = 1 / 3 := by
  have : z = 3 / 2 := by linarith
  rw [ha, this]; norm_num

/-! ## Measurements -/

axiom bF : ℝ
axiom bF_bar : (pm 0.324 0.002).mem bF
axiom bF2 : ℝ
axiom bF2_bar : (pm 0.341 0.002).mem bF2
axiom bM : ℝ
axiom bM_bar : (pm 0.325 0.002).mem bM
axiom growth : ℝ
axiom growth_bar : (pm 0.336 0.011).mem growth

theorem mean_field_outside_error_bar : bF < 1 / 2 ∧ bF2 < 1 / 2 ∧ bM < 1 / 2 := by
  have a : bF ≤ (0.324 : ℝ) + 0.002 := bF_bar.2
  have b : bF2 ≤ (0.341 : ℝ) + 0.002 := bF2_bar.2
  have c : bM ≤ (0.325 : ℝ) + 0.002 := bM_bar.2
  refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem ising_within_error_bar : (pm 0.325 0.002).mem 0.32648 := by
  constructor
  · show (0.325 : ℝ) - 0.002 ≤ 0.32648
    norm_num
  · show (0.32648 : ℝ) ≤ 0.325 + 0.002
    norm_num

theorem ising_close : ¬ (pm 0.324 0.002).mem 0.32648 ∧ (0.32648 : ℝ) - (0.324 + 0.002) < 0.001 := by
  constructor
  · intro h
    have h2 : (0.32648 : ℝ) ≤ 0.324 + 0.002 := h.2
    norm_num at h2
  · norm_num

theorem fluids_disagree : bF < bF2 := by
  have a : bF ≤ (0.324 : ℝ) + 0.002 := bF_bar.2
  have b : (0.341 : ℝ) - 0.002 ≤ bF2 := bF2_bar.1
  linarith

theorem kpz_within_error_bar : (pm 0.336 0.011).mem (1 / 3) := by
  constructor
  · show (0.336 : ℝ) - 0.011 ≤ 1 / 3
    norm_num
  · show (1 / 3 : ℝ) ≤ 0.336 + 0.011
    norm_num

theorem linear_growth_outside_error_bar : 1 / 4 < growth := by
  have b : (0.336 : ℝ) - 0.011 ≤ growth := growth_bar.1
  linarith

end

end WikiPhysics.UniversalityClass
