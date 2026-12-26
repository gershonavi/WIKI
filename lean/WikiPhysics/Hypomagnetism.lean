import Mathlib

/-!
# Hypomagnetic conditions: passive and active shielding

Theory:
* thin cylindrical shell in a transverse field:
  S = ((μ+1)² - (μ-1)²(a/b)²)/(4μ); with (a/b)² ≈ 1 - 2t/a this is
  1 + (μ-1)² t/(2 μ a) ≈ 1 + μ t / D;
* Helmholtz pair: B = (4/5)^{3/2} μ0 N I / R.

Worked examples (article): μ_r = 20000, t = 1 mm, D = 0.5 m gives S = 41;
cancelling 50 μT with R = 0.5 m and N = 50 needs about 0.556 A.

No experimental axiom: the inputs are typical design values, and the checks are
arithmetic and algebraic consequences of the formulas.
-/

namespace WikiPhysics.Hypomagnetism

noncomputable section

/-- the thin-wall expansion of the exact shielding factor -/
theorem thin_wall (μ t a : ℝ) (hμ : μ ≠ 0) (ha : a ≠ 0) :
    ((μ + 1) ^ 2 - (μ - 1) ^ 2 * (1 - 2 * t / a)) / (4 * μ)
      = 1 + (μ - 1) ^ 2 * t / (2 * μ * a) := by
  first | (field_simp; ring) | field_simp

def shieldApprox (μ t D : ℝ) : ℝ := 1 + μ * t / D

theorem shield_example : shieldApprox 20000 0.001 0.5 = 41 := by
  unfold shieldApprox; norm_num

theorem inside_field : 1.21 < (50 : ℝ) / 41 ∧ (50 : ℝ) / 41 < 1.23 := by
  constructor <;> norm_num

/-- Helmholtz centre: two loops at ±R/2 give (4/5)^{3/2}·(μ0 I / R), written with
(5R²/4)^{3/2} = (5/4) R² · √(5/4) · R -/
theorem helmholtz_centre (R : ℝ) (hR : 0 < R) :
    2 * (R ^ 2 / (2 * ((5 / 4) * R ^ 2 * (Real.sqrt (5 / 4) * R))))
      = 1 / ((5 / 4) * Real.sqrt (5 / 4) * R) := by
  have hs : 0 < Real.sqrt (5 / 4) := Real.sqrt_pos.mpr (by norm_num)
  first | (field_simp; ring) | field_simp

/-- (4/5)^{3/2} = 0.8·√0.8 is between 0.7155 and 0.7156 -/
theorem k_bounds : 0.7155 < 0.8 * Real.sqrt 0.8 ∧ 0.8 * Real.sqrt 0.8 < 0.7156 := by
  have h1 : (0.89442 : ℝ) < Real.sqrt 0.8 := by
    rw [show (0.89442 : ℝ) = Real.sqrt (0.89442 ^ 2) by rw [Real.sqrt_sq]; norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h2 : Real.sqrt 0.8 < 0.89445 := by
    rw [show (0.89445 : ℝ) = Real.sqrt (0.89445 ^ 2) by rw [Real.sqrt_sq]; norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  constructor <;> nlinarith

/-- current to cancel 50 μT (μ0 = 4π·1e-7) is between 0.555 and 0.557 A -/
theorem helmholtz_current :
    0.555 < 50e-6 * 0.5 / (0.7155 * (4 * Real.pi * 1e-7) * 50) ∧
    50e-6 * 0.5 / (0.7155 * (4 * Real.pi * 1e-7) * 50) < 0.557 := by
  have hp1 := Real.pi_gt_d4
  have hp2 := Real.pi_lt_d4
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

end

end WikiPhysics.Hypomagnetism
