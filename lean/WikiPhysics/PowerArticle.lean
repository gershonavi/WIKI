import WikiPhysics.Basic

/-!
# Power (physics) — הספק

* Measured value (axiom, published bar, Kopp & Lean 2011): the total solar irradiance, 1360.8 ± 0.5 W/m².
  `sun_within_error_bar`: the nominal solar luminosity 3.828 × 10²⁶ W spread over a sphere of radius 1 au lies in
  the bar. The IAU chose the nominal luminosity to fit such measurements: a consistency check, not a prediction.
* `max_power`: a source with internal resistance r delivers at most E²/(4r); `max_power_attained`: at R = r.
* `ac_average`: the AC power V₀I₀ sin x sin(x − φ) = ½V₀I₀(cos φ − cos(2x − φ)).
* `force_velocity`: the derivative of ½mv² is (m v')v (one dimension).
* `horsepower_mech`, `horsepower_metric`, `stairs`, `car100`, `kettle`, `line_loss`, `diet`: the worked numbers.
* Not proved: the relativistic form, the time average of the cosine over a period, the table of magnitudes.
-/

namespace WikiPhysics.PowerArticle

noncomputable section

axiom tsi : ℝ
axiom tsi_bar : (1360.8 : ℝ) - 0.5 ≤ tsi ∧ tsi ≤ (1360.8 : ℝ) + 0.5

theorem sun_within_error_bar :
    (1360.8 : ℝ) - 0.5 ≤ 3.828e26 / (4 * Real.pi * (1.495978707e11 : ℝ) ^ 2) ∧
    3.828e26 / (4 * Real.pi * (1.495978707e11 : ℝ) ^ 2) ≤ (1360.8 : ℝ) + 0.5 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have hp : (0 : ℝ) < 4 * Real.pi * (1.495978707e11 : ℝ) ^ 2 := by positivity
  constructor
  · rw [le_div_iff₀ hp]; norm_num at *; linarith
  · rw [div_le_iff₀ hp]; norm_num at *; linarith

theorem max_power (E R r : ℝ) (hR : 0 < R) (hr : 0 < r) :
    E ^ 2 * R / (R + r) ^ 2 ≤ E ^ 2 / (4 * r) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (sq_nonneg E) (sq_nonneg (R - r))]

theorem max_power_attained (E r : ℝ) (hr : 0 < r) : E ^ 2 * r / (r + r) ^ 2 = E ^ 2 / (4 * r) := by
  field_simp; ring

theorem battery : (9 : ℝ) ^ 2 * 1 / (1 + 1) ^ 2 = 20.25 ∧ (9 : ℝ) ^ 2 * 9 / (9 + 1) ^ 2 = 7.29 := by
  constructor <;> norm_num

theorem ac_average (V I x p : ℝ) :
    V * I * (Real.sin x * Real.sin (x - p)) = V * I / 2 * (Real.cos p - Real.cos (2 * x - p)) := by
  have h1 : Real.cos p = Real.cos (x - (x - p)) := by congr 1; ring
  have h2 : Real.cos (2 * x - p) = Real.cos (x + (x - p)) := by congr 1; ring
  rw [h1, h2, Real.cos_sub x (x - p), Real.cos_add x (x - p)]; ring

theorem force_velocity (m : ℝ) (v : ℝ → ℝ) (a t : ℝ) (hv : HasDerivAt v a t) :
    HasDerivAt (fun s => 1 / 2 * m * (v s) ^ 2) (m * a * v t) t := by
  have h := (hv.pow 2).const_mul (1 / 2 * m)
  convert h using 1
  simp; ring

theorem horsepower_mech : (745.69 : ℝ) < 550 * 0.3048 * 4.4482216152605 ∧
    550 * 0.3048 * 4.4482216152605 < (745.71 : ℝ) := by constructor <;> norm_num

theorem horsepower_metric : (75 : ℝ) * 9.80665 = 735.49875 := by norm_num

theorem stairs : (137 : ℝ) < 70 * 9.81 * 12 / 60 ∧ 70 * 9.81 * 12 / 60 < (137.5 : ℝ) ∧
    (549 : ℝ) < 70 * 9.81 * 12 / 15 ∧ 70 * 9.81 * 12 / 15 < (549.5 : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

theorem car100 : (12400 : ℝ) < (147.15 + 0.39 * (100 / 3.6) ^ 2) * (100 / 3.6) ∧
    (147.15 + 0.39 * (100 / 3.6) ^ 2) * (100 / 3.6) < (12450 : ℝ) := by constructor <;> norm_num

theorem kettle (V R : ℝ) : (V / 2) ^ 2 / R = V ^ 2 / R / 4 := by ring

theorem line_loss : ((1000000 : ℝ) / 10000) ^ 2 * 2 = 20000 ∧ ((1000000 : ℝ) / 100000) ^ 2 * 2 = 200 := by
  constructor <;> norm_num

theorem diet : (96.8 : ℝ) < 2000 * 4184 / 86400 ∧ 2000 * 4184 / 86400 < (96.9 : ℝ) := by
  constructor <;> norm_num

end

end WikiPhysics.PowerArticle
