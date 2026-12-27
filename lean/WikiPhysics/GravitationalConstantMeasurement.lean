import Mathlib

/-!
# Gravitational constant — קבוע הכבידה

G in units of 10⁻¹¹ m³ kg⁻¹ s⁻² where stated.

* `cavendish_formula`: κθ = GMmL/r² and κ = (4π²/T²)(mL²/2) give G = 2π²Lr²θ/(MT²).
* `cavendish_numbers`: with dimensions close to Cavendish's the formula gives 6.3–6.5.
* `cavendish_density_within_error_bar`: his density 5448 kg/m³ gives a G that agrees with the modern value (axiom, CODATA
  6.67430 ± 0.00015) within 0.12, i.e. 2 %; OUR bar.
* `HUST_first_within_error_bar`: 6.674184 lies inside the CODATA bar; `HUST_methods_disagree`: the two 2018 results
  (two axioms, ±0.000078 published) differ by more than the sum of their one-sigma bars.
* `earth_mass`, `earth_density`, `proton_ratio`, `two_people`: the remaining numbers.
-/

namespace WikiPhysics.GravitationalConstantMeasurement

noncomputable section

theorem cavendish_formula (G M m L r T θ κ : ℝ) (hM : M ≠ 0) (hm : m ≠ 0) (hL : L ≠ 0) (hr : r ≠ 0) (hT : T ≠ 0)
    (h1 : κ * θ * r ^ 2 = G * M * m * L) (h2 : κ * T ^ 2 = 4 * Real.pi ^ 2 * (m * L ^ 2 / 2)) :
    G = 2 * Real.pi ^ 2 * L * r ^ 2 * θ / (M * T ^ 2) := by
  have hd : M * T ^ 2 ≠ 0 := mul_ne_zero hM (pow_ne_zero 2 hT)
  rw [eq_div_iff hd]
  have h3 : (m * L) * (G * (M * T ^ 2)) = (m * L) * (2 * Real.pi ^ 2 * L * r ^ 2 * θ) := by
    linear_combination (-(T ^ 2)) * h1 + (θ * r ^ 2) * h2
  exact mul_left_cancel₀ (mul_ne_zero hm hL) h3

theorem cavendish_numbers :
    (6.3e-11 : ℝ) < 2 * Real.pi ^ 2 * 1.86 * 0.225 ^ 2 * 0.0044 / (158 * 900 ^ 2) ∧
      2 * Real.pi ^ 2 * 1.86 * 0.225 ^ 2 * 0.0044 / (158 * 900 ^ 2) < (6.5e-11 : ℝ) := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have q1 : (9.8690 : ℝ) < Real.pi ^ 2 := by nlinarith
  have q2 : Real.pi ^ 2 < (9.8697 : ℝ) := by nlinarith
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith

/-- CODATA 2022 value, units 10⁻¹¹ -/
axiom Gcodata : ℝ
axiom Gcodata_bar : |Gcodata - 6.67430| ≤ 0.00015

/-- 3g/(4πRρ)·10¹¹ with Cavendish's density -/
def GfromDensity : ℝ := 3 * 9.82 / (4 * Real.pi * 6.371e6 * 5448) * 1e11

theorem density_value : 6.74 < GfromDensity ∧ GfromDensity < 6.77 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have p0 := Real.pi_pos
  have e : GfromDensity = 3 * 9.82 * 1e11 / (4 * Real.pi * 6.371e6 * 5448) := by unfold GfromDensity; ring
  rw [e]
  constructor
  · rw [lt_div_iff₀ (by positivity)]; linarith
  · rw [div_lt_iff₀ (by positivity)]; linarith

theorem cavendish_density_within_error_bar : |GfromDensity - Gcodata| ≤ 0.12 := by
  have h := abs_le.mp Gcodata_bar
  obtain ⟨h1, h2⟩ := density_value
  rw [abs_le]
  constructor <;> linarith [h.1, h.2]

axiom torsionPeriod : ℝ
axiom torsionPeriod_bar : |torsionPeriod - 6.674184| ≤ 0.000078
axiom torsionFeedback : ℝ
axiom torsionFeedback_bar : |torsionFeedback - 6.674484| ≤ 0.000078

theorem HUST_first_within_error_bar : |(6.674184 : ℝ) - 6.67430| ≤ 0.00015 := by
  rw [abs_le]; constructor <;> norm_num

theorem HUST_methods_disagree : 0.00014 < |torsionFeedback - torsionPeriod| := by
  have h1 := abs_le.mp torsionPeriod_bar
  have h2 := abs_le.mp torsionFeedback_bar
  rw [lt_abs]
  left
  linarith [h1.2, h2.1]

theorem earth_mass :
    (5.97e24 : ℝ) < 3.986004418e14 / 6.67430e-11 ∧ (3.986004418e14 : ℝ) / 6.67430e-11 < 5.98e24 := by
  constructor <;> norm_num

theorem proton_ratio :
    (8.0e-37 : ℝ) < 6.6743e-11 * 1.67262e-27 ^ 2 / (8.98755e9 * 1.602177e-19 ^ 2) ∧
      6.6743e-11 * 1.67262e-27 ^ 2 / (8.98755e9 * 1.602177e-19 ^ 2) < (8.2e-37 : ℝ) := by
  constructor <;> norm_num

theorem two_people : (3.2e-7 : ℝ) < 6.6743e-11 * 70 * 70 ∧ (6.6743e-11 : ℝ) * 70 * 70 < 3.3e-7 := by
  constructor <;> norm_num

end

end WikiPhysics.GravitationalConstantMeasurement
