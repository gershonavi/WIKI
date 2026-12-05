import WikiPhysics.Basic

/-!
# Focal length

Checks for the Hebrew article "אורך מוקד":

* thin-lens equation: focusing a 50 mm lens on a subject at 1 m needs `s₂ = 1000/19 mm`,
  an extension between 2.63 and 2.64 mm; image at `2f` for an object at `2f`;
* a diverging lens collimates light only from a *virtual* object: `1/u = 1/f` with `f < 0`
  forces `u < 0`;
* the mirror equation with `f = -R/2` (optical-design sign convention);
* lensmaker's equation for a thick biconvex lens (`n = 1.5`, `R = ±50 mm`, `d = 10 mm`):
  `f` between 51.7 and 51.8 mm, back focal distance between 48.2 and 48.3 mm;
* two thin lenses: ray-transfer product gives `P = P₁ + P₂ - d P₁ P₂`; 2 D + 0.5 D at 1 cm
  is 2.49 D;
* the full-frame diagonal `√(36² + 24²)` is between 43.2 and 43.3 mm;
* angle of view: `tan(θ/2) = x/(2f)`, so doubling `f` halves `tan(θ/2)` — not `θ`.
-/

namespace WikiPhysics.FocalLength

open WikiPhysics

/-- Image distance from the thin-lens equation. -/
noncomputable def image (f u : ℝ) : ℝ := 1 / (1 / f - 1 / u)

theorem focus_one_metre : image 50 1000 = 1000 / 19 ∧
    2.63 < image 50 1000 - 50 ∧ image 50 1000 - 50 < 2.64 := by
  norm_num [image]

theorem two_f (f : ℝ) (hf : f ≠ 0) : image f (2 * f) = 2 * f := by
  unfold image
  have h : 1 / f - 1 / (2 * f) = 1 / (2 * f) := by field_simp <;> ring
  rw [h, one_div_one_div]

/-- Lateral magnification `m = -v/u`: at `u = f/2` the image is virtual (`v = -f`) and upright,
twice the size. -/
theorem half_f (f : ℝ) (hf : f ≠ 0) : image f (f / 2) = -f ∧ -(image f (f / 2)) / (f / 2) = 2 := by
  have h : image f (f / 2) = -f := by
    unfold image
    have : 1 / f - 1 / (f / 2) = -(1 / f) := by field_simp <;> ring
    rw [this, div_neg, one_div_one_div]
  refine ⟨h, ?_⟩
  rw [h]
  field_simp <;> ring

/-- To send out a collimated beam (`1/v = 0`) the object must satisfy `1/u = 1/f`; for a
diverging lens (`f < 0`) this is a virtual object, `u < 0`. -/
theorem diverging_collimate (f u : ℝ) (hf : f < 0) (h : 1 / u = 1 / f) : u < 0 := by
  have hu : u = f := by
    have hf0 : f ≠ 0 := hf.ne
    have hu0 : u ≠ 0 := by
      intro hu0
      rw [hu0, div_zero] at h
      have : 1 / f < 0 := div_neg_of_pos_of_neg one_pos hf
      linarith
    rw [div_eq_div_iff hu0 hf0] at h
    linarith
  rw [hu]; exact hf

/-- Concave mirror with `R = -100 mm` (design convention): `f = -R/2 = 50 mm`. -/
theorem mirror : -(-100 : ℝ) / 2 = 50 := by norm_num

/-- Lensmaker's equation for a thick lens. -/
noncomputable def power (n R1 R2 d : ℝ) : ℝ := (n - 1) * (1 / R1 - 1 / R2 + (n - 1) * d / (n * R1 * R2))

theorem thick_lens :
    51.7 < 1 / power 1.5 50 (-50) 10 ∧ 1 / power 1.5 50 (-50) 10 < 51.8 ∧
      48.2 < 1 / power 1.5 50 (-50) 10 * (1 - (1.5 - 1) * 10 / (1.5 * 50)) ∧
      1 / power 1.5 50 (-50) 10 * (1 - (1.5 - 1) * 10 / (1.5 * 50)) < 48.3 := by
  norm_num [power]

/-- A thin lens (`d = 0`) reduces to `(n-1)(1/R₁ - 1/R₂)`. -/
theorem thin_limit (n R1 R2 : ℝ) : power n R1 R2 0 = (n - 1) * (1 / R1 - 1 / R2) := by
  simp [power]

/-- Ray-transfer bookkeeping for two thin lenses a distance `d` apart: after lens 1 the ray
`(y, θ)` becomes `(y, θ - P₁ y)`, after the gap `(y + d(θ - P₁y), θ - P₁ y)`, after lens 2 the
angle is `θ - P₁y - P₂(y + d(θ - P₁ y))`. For an incoming parallel ray (`θ = 0`) the outgoing
angle is `-(P₁ + P₂ - d P₁ P₂) y`. -/
theorem two_lenses (P1 P2 d y : ℝ) :
    (0 - P1 * y) - P2 * (y + d * (0 - P1 * y)) = -((P1 + P2 - d * P1 * P2) * y) := by
  ring

theorem two_lenses_example : (2.0 : ℝ) + 0.5 - 0.01 * 2.0 * 0.5 = 2.49 := by norm_num

/-- Full-frame diagonal. -/
theorem full_frame_diag : (43.2 : ℝ) ^ 2 < 36 ^ 2 + 24 ^ 2 ∧ (36 : ℝ) ^ 2 + 24 ^ 2 < 43.3 ^ 2 := by
  norm_num

/-- The pinhole model: `tan(θ/2) = x/(2f)`; doubling the focal length halves the tangent of the
half-angle. -/
theorem half_angle (x f : ℝ) (hf : f ≠ 0) : x / (2 * (2 * f)) = (x / (2 * f)) / 2 := by
  field_simp <;> ring

/-- Crop factor: on a sensor 1.5 times smaller, a 50 mm lens frames like a 75 mm lens. -/
theorem crop : (50 : ℝ) * 1.5 = 75 := by norm_num

end WikiPhysics.FocalLength
