import WikiPhysics.Basic

/-!
# Boussinesq approximation for water waves (קירוב בוסינסק לגלי מים)

**No experimental axiom**: the article compares approximations with the exact
linear dispersion relation (a theorem of potential flow), and gives Russell's
empirical speed law only as a historical comparison.

Checks:
* dispersion: substituting plane waves into the linearised equations gives the
  2×2 determinant `ω²(1 + k²h²/3) − g h k² = 0` (written as the determinant of the
  coefficient matrix);
* series: `1/(1 + q²/3) − (1 − q²/3) = (q⁴/9)/(1 + q²/3)`, and the Padé form
  `(1 + q²/15)(1 − 2q²/5 + 4q⁴/25) = 1 − q²/3 + 2q⁴/15 + O(q⁶)` (exact polynomial);
* at `kh = 1`: `tanh 1 = (e² − 1)/(e² + 1)` lies between 0.7615 and 0.7617 (from the
  Mathlib bounds on `e`), against the Boussinesq value 3/4;
* solitary wave: with `S² + T² = 1`, `4κ²S²T² − 2κ²S⁴ = 4κ²S² − 6κ²S⁴`, and the two
  coefficient equations of the integrated KdV traveling-wave ODE hold for
  `κ² = 3a/(4h³)` and `c = c₀(1 + a/(2h))`;
* worked example: `κ² = 6/4000` and `√(9.81·10)·1.1` between 10.89 and 10.90 m/s.
-/

namespace WikiPhysics.BoussinesqWaterWaves

open WikiPhysics

theorem dispersion_det (ω k h g : ℝ) :
    (-ω) * (-ω * (1 + k ^ 2 * h ^ 2 / 3)) - (k * h) * (k * g) =
      ω ^ 2 * (1 + k ^ 2 * h ^ 2 / 3) - g * h * k ^ 2 := by ring

theorem boussinesq_series (q : ℝ) :
    1 / (1 + q ^ 2 / 3) - (1 - q ^ 2 / 3) = (q ^ 4 / 9) / (1 + q ^ 2 / 3) := by
  have h : (1 + q ^ 2 / 3) ≠ 0 := by positivity
  first | (field_simp; ring) | field_simp

theorem pade_series (q : ℝ) :
    (1 + q ^ 2 / 15) * (1 - 2 * q ^ 2 / 5 + 4 * q ^ 4 / 25) =
      1 - q ^ 2 / 3 + 2 * q ^ 4 / 15 + 4 * q ^ 6 / 375 := by ring

theorem tanh_one : 0.7615 < (Real.exp 2 - 1) / (Real.exp 2 + 1) ∧
    (Real.exp 2 - 1) / (Real.exp 2 + 1) < 0.7617 := by
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  have e2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  have hl : 7.389056 < Real.exp 2 := by rw [e2]; nlinarith
  have hu : Real.exp 2 < 7.389057 := by rw [e2]; nlinarith
  have hp : 0 < Real.exp 2 + 1 := by positivity
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

theorem sech_sq_second (κ S T : ℝ) (h : S ^ 2 + T ^ 2 = 1) :
    4 * κ ^ 2 * S ^ 2 * T ^ 2 - 2 * κ ^ 2 * S ^ 4 = 4 * κ ^ 2 * S ^ 2 - 6 * κ ^ 2 * S ^ 4 := by
  have : T ^ 2 = 1 - S ^ 2 := by linarith
  rw [this]; ring

theorem kdv_coefficients (c0 a h : ℝ) (hh : h ≠ 0) :
    let κ2 := 3 * a / (4 * h ^ 3)
    let c := c0 * (1 + a / (2 * h))
    (3 * c0 / (4 * h) * a ^ 2 - c0 * h ^ 2 / 6 * 6 * κ2 * a = 0) ∧
    ((c0 - c) * a + c0 * h ^ 2 / 6 * 4 * κ2 * a = 0) := by
  intro κ2 c
  simp only [κ2, c]
  constructor
  · first | (field_simp; ring) | field_simp
  · first | (field_simp; ring) | field_simp

theorem example_numbers : (3:ℝ) * 2 / (4 * 10 ^ 3) = 0.0015 ∧
    10.89 < Real.sqrt (9.81 * 10) * 1.1 ∧ Real.sqrt (9.81 * 10) * 1.1 < 10.90 := by
  refine ⟨by norm_num, ?_, ?_⟩
  · have : (9.9:ℝ) < Real.sqrt (9.81 * 10) := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  · have : Real.sqrt (9.81 * 10) < 9.909 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith

end WikiPhysics.BoussinesqWaterWaves
