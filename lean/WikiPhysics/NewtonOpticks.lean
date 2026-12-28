import WikiPhysics.Basic

/-!
# Newton's Opticks (אופטיקס)

The numbers that Newton reports in the book, read in modern terms.
* Refractive indices 77/50 and 78/50; chromatic blur 1/55 of the aperture.
* The ring geometry `d ≈ r²/2R` and the thickness 1/178000 inch, which is a quarter wavelength.

**Experimental axiom**: wavelength of the light Newton describes as the brightest, between yellow and orange;
the interval 565–600 nm is the modern range of those colours and is **our** bar. Newton's thickness,
multiplied by four, lies inside it.
-/

namespace WikiPhysics.NewtonOpticks

noncomputable section

axiom lamYellow : ℝ
/-- nanometres; our bar -/
axiom lamYellow_bar : (565 : ℝ) ≤ lamYellow ∧ lamYellow ≤ 600
/-- 1/178000 inch in nanometres, times four -/
def lamNewton : ℝ := 4 * (25.4e6 / 178000)
theorem newton_value : |lamNewton - 570.8| < 0.1 := by unfold lamNewton; rw [abs_lt]; constructor <;> norm_num
theorem newton_within_error_bar : (565 : ℝ) ≤ lamNewton ∧ lamNewton ≤ 600 := by
  unfold lamNewton; constructor <;> norm_num

/-- sphere of radius `R`: exact relation behind `d = r²/2R` -/
theorem ring_geometry (R r d : ℝ) (h : R ^ 2 = (R - d) ^ 2 + r ^ 2) : 2 * R * d = r ^ 2 + d ^ 2 := by
  linear_combination h
/-- bright rings at odd multiples of `q = λ/4`: squared radii in the ratio 1 : 3 : 5 -/
theorem ring_ratio (R q : ℝ) : 2 * R * (3 * q) = 3 * (2 * R * q) ∧ 2 * R * (5 * q) = 5 * (2 * R * q) := by
  constructor <;> ring

theorem indices : (77 : ℝ) / 50 = 1.54 ∧ (78 : ℝ) / 50 = 1.56 := by norm_num
theorem focal_spread : ((78 : ℝ) / 50 - 77 / 50) / (1.55 - 1) = 1 / 27.5 := by norm_num
theorem blur : (1 / 27.5 : ℝ) / 2 = 1 / 55 ∧ |(100 : ℝ) / 55 - 1.8| < 0.02 := by
  refine ⟨by norm_num, ?_⟩; rw [abs_lt]; constructor <;> norm_num
/-- against the diffraction spot of a 10 cm lens with 1 m focal length, in millimetres -/
theorem blur_against_diffraction : 100 < (100 / 55 : ℝ) / (2.44 * 550e-6 * 1000 / 100) := by norm_num

end

end WikiPhysics.NewtonOpticks
