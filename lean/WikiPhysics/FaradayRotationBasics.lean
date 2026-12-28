import WikiPhysics.Basic

/-!
# Faraday effect — אפקט פאראדיי

* `two_circles_x`, `two_circles_y`: the sum of two circular motions with phases φ₁, φ₂ is linear, at the angle (φ₂ − φ₁)/2.
* `becquerel_step`: substituting n₂ − n₁ = 2ω_L dn/dω. `plasma_step`: the λ² law from the difference ω_p²ω_c/ω³.
* `rm_axiom`, `dm_axiom`: LOFAR values for PSR B0329+54 (Sobey et al. 2019), RM = −64.33 ± 0.06 rad/m², DM = 26.7624 ± 0.0008 pc/cm³,
  published uncertainties. `mean_field`: the mean field lies between −2.965 and −2.958 μG with the factor 1.232.
* Verdet constants are tabulated values without uncertainties and enter as given numbers. `water_ratio`: Becquerel's formula with
  λ dn/dλ ≈ −0.02 exceeds the measured 3.81 by a factor of about 1.5.
-/

namespace WikiPhysics.FaradayRotationBasics

noncomputable section

theorem two_circles_x (u a b : ℝ) :
    Real.cos (u - a) + Real.cos (u - b) = 2 * Real.cos ((b - a) / 2) * Real.cos (u - (a + b) / 2) := by
  have h1 : u - a = (u - (a + b) / 2) + (b - a) / 2 := by ring
  have h2 : u - b = (u - (a + b) / 2) - (b - a) / 2 := by ring
  have k1 := Real.cos_add (u - (a + b) / 2) ((b - a) / 2)
  have k2 := Real.cos_sub (u - (a + b) / 2) ((b - a) / 2)
  rw [h1, h2]
  linear_combination k1 + k2

theorem two_circles_y (u a b : ℝ) :
    Real.sin (u - a) - Real.sin (u - b) = 2 * Real.sin ((b - a) / 2) * Real.cos (u - (a + b) / 2) := by
  have h1 : u - a = (u - (a + b) / 2) + (b - a) / 2 := by ring
  have h2 : u - b = (u - (a + b) / 2) - (b - a) / 2 := by ring
  have k1 := Real.sin_add (u - (a + b) / 2) ((b - a) / 2)
  have k2 := Real.sin_sub (u - (a + b) / 2) ((b - a) / 2)
  rw [h1, h2]
  linear_combination k1 - k2

theorem becquerel_step (w d c0 e B m n' : ℝ) :
    w * d / (2 * c0) * (2 * (e * B / (2 * m)) * n') = e / (2 * m * c0) * (w * n') * B * d := by
  ring

theorem plasma_step (w c0 wp2 wc : ℝ) (hw : w ≠ 0) : w / (2 * c0) * (wp2 * wc / w ^ 3) = wp2 * wc / (2 * c0 * w ^ 2) := by
  by_cases hc : c0 = 0
  · simp [hc]
  · first | (field_simp; done) | (field_simp; ring)

theorem conversion : |(3.14159265 / (180 * 60) / 1e-6 : ℝ) - 290.9| < 0.1 ∧ |(0.0131 * 290.9 : ℝ) - 3.81| < 0.01 := by
  refine ⟨?_, ?_⟩ <;> rw [abs_lt] <;> constructor <;> norm_num

theorem electron_constant : |(1.602177e-19 / (2 * 9.109384e-31 * 2.997925e8) : ℝ) - 293.3| < 0.1 := by
  rw [abs_lt]; constructor <;> norm_num

theorem water_ratio : (1.5 : ℝ) < 293.3 * 0.02 / 3.81 ∧ (293.3 * 0.02 / 3.81 : ℝ) < 1.6 := by constructor <;> norm_num

theorem isolator : Real.cos (Real.pi / 4 + Real.pi / 4) = 0 := by
  rw [show Real.pi / 4 + Real.pi / 4 = Real.pi / 2 by ring, Real.cos_pi_div_two]

theorem analyser (b : ℝ) : Real.cos (Real.pi / 4 - b) ^ 2 = 1 / 2 * (1 + Real.sin (2 * b)) := by
  rw [Real.cos_sq, show 2 * (Real.pi / 4 - b) = Real.pi / 2 - 2 * b by ring, Real.cos_pi_div_two_sub]; ring

theorem crystal_length : |(0.785398 / 134 : ℝ) - 0.00586| < 0.00001 ∧ |(0.785398 / 3.81 : ℝ) - 0.206| < 0.001 := by
  refine ⟨?_, ?_⟩ <;> rw [abs_lt] <;> constructor <;> norm_num

axiom RM : ℝ
axiom DM : ℝ
axiom rm_axiom : |RM - (-64.33)| ≤ 0.06
axiom dm_axiom : |DM - 26.7624| ≤ 0.0008

theorem mean_field : (-2.965 : ℝ) < 1.232 * RM / DM ∧ 1.232 * RM / DM < (-2.958 : ℝ) := by
  have h1 := abs_le.mp rm_axiom
  have h2 := abs_le.mp dm_axiom
  have hp : 0 < DM := by linarith [h2.1]
  constructor
  · rw [lt_div_iff₀ hp]; linarith [h1.1, h1.2, h2.1, h2.2]
  · rw [div_lt_iff₀ hp]; linarith [h1.1, h1.2, h2.1, h2.2]

theorem current_sensor : |(4.83 * 1.2566e-6 * 20 * 1000 : ℝ) - 0.121| < 0.001 := by rw [abs_lt]; constructor <;> norm_num

end

end WikiPhysics.FaradayRotationBasics
