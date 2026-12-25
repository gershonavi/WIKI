import WikiPhysics.Basic

/-!
# Stern's experiment on molecular speeds (ניסוי שטרן, 1920)

**No experimental axiom.** Stern's 1920 result (silver atoms at about 1200 °C, mean speed
of the order of 600 m/s) was compared with kinetic theory to about 10 %; no published
value with a formal error bar is used. The file checks:
* the geometry: flight time `(R − r)/v`, displacement of the outer cylinder
  `s = ωR(R − r)/v`, hence `v = ωR(R − r)/s`;
* the centroid of the deposit: for the beam flux `v³e^{−av²}`, with `b = √a`,
  `⟨1/v⟩ = (√π/(4b³))/(1/(2b⁴)) = √π b/2`, which is `1/v̄` for the mean speed in the gas
  `v̄ = 2/(√π b) = √(8kT/πm)`;
* the worked example `ω = 282.74 rad/s`, `R = 0.08 m`, `R − r = 0.07 m`, `v = 600 m/s`:
  `s` between 2.63 and 2.64 mm.
-/

namespace WikiPhysics.SternVelocityExperiment

open Real

theorem speed_from_shift (ω R d v s : ℝ) (hv : v ≠ 0) (hs : s ≠ 0)
    (h : s = ω * R * d / v) : v = ω * R * d / s := by
  rw [eq_div_iff hs]
  rw [h]
  field_simp

theorem centroid (b : ℝ) (hb : 0 < b) :
    (Real.sqrt π / (4 * b ^ 3)) / (1 / (2 * b ^ 4)) = Real.sqrt π * b / 2 := by
  have : b ≠ 0 := hb.ne'
  field_simp
  ring

theorem centroid_is_mean_speed (b : ℝ) (hb : 0 < b) :
    1 / (Real.sqrt π * b / 2) = 2 / (Real.sqrt π * b) := by
  have h1 : 0 < Real.sqrt π := Real.sqrt_pos.mpr Real.pi_pos
  have : Real.sqrt π * b ≠ 0 := (mul_pos h1 hb).ne'
  field_simp

theorem shift_example : (2.63e-3:ℝ) < 282.74 * 0.08 * 0.07 / 600 ∧ 282.74 * 0.08 * 0.07 / 600 < (2.64e-3:ℝ) := by
  constructor <;> norm_num

end WikiPhysics.SternVelocityExperiment
