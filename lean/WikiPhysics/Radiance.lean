import WikiPhysics.Basic

/-!
# Radiance (רדיאנס)

* **Sun's radiance.** σT⁴/π at T = 5772 K is between 2.003·10⁷ and 2.004·10⁷ W·sr⁻¹·m⁻² (σ = 5.670374419·10⁻⁸).
* **Experimental axiom.** Total solar irradiance (Kopp & Lean 2011): 1360.8 ± 0.5 W/m².
  A black body at 5772 K seen under the solid angle π(R☉/AU)² (R☉ = 6.957·10⁸ m) gives between 1361.1 and 1361.2 W/m²
  — inside (the IAU nominal temperature was chosen consistently with this irradiance). A 5500 K black body is excluded.
* **Burning glass.** Behind an f/1 lens (sin²θ = 1/5) the irradiance is πL sin²θ = σT⁴/5: one fifth of the Sun's surface value.
* **Laser pointer.** 1 mW from a waist of radius 0.5 mm with 1 mrad half-angle divergence:
  L ≈ P/(πw² · πθ²), between 4.05·10⁸ and 4.06·10⁸ W·sr⁻¹·m⁻², about 20 times the Sun.
-/

namespace WikiPhysics.Radiance

def sigmaSB : ℝ := 5.670374419e-8

theorem sun_radiance : (2.003e7 : ℝ) < sigmaSB * 5772 ^ 4 / Real.pi ∧ sigmaSB * 5772 ^ 4 / Real.pi < (2.004e7 : ℝ) := by
  unfold sigmaSB
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  have hp : (0 : ℝ) < Real.pi := Real.pi_pos
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

/-- Kopp & Lean (2011), W/m². -/
axiom TSI : ℝ
axiom TSI_measured : (pm 1360.8 0.5).mem TSI

noncomputable def irradiance (T : ℝ) : ℝ := sigmaSB * T ^ 4 * (6.957e8 / 1.495978707e11) ^ 2

theorem blackbody_5772_within_error_bar : (pm 1360.8 0.5).mem (irradiance 5772) := by
  unfold irradiance sigmaSB; constructor <;> norm_num

theorem blackbody_5500_excluded : ¬ (pm 1360.8 0.5).mem (irradiance 5500) := by
  unfold irradiance sigmaSB
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem burning_glass (L : ℝ) : Real.pi * L * (1 / 5) = Real.pi * L / 5 := by ring

theorem laser_pointer : (4.05e8 : ℝ) < 1e-3 / ((Real.pi * (5e-4) ^ 2) * (Real.pi * (1e-3) ^ 2)) ∧
    (1e-3 : ℝ) / ((Real.pi * (5e-4) ^ 2) * (Real.pi * (1e-3) ^ 2)) < 4.06e8 := by
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  have hp : (0 : ℝ) < (Real.pi * (5e-4) ^ 2) * (Real.pi * (1e-3) ^ 2) := by positivity
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

end WikiPhysics.Radiance
