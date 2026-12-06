import WikiPhysics.Basic

/-!
# Ray (optics) (קרן (אופטיקה))

* **Snell at 30°, air → glass (n = 1.5).** sin θₜ = sin 30° / 1.5 = 1/3.
* **Normal-incidence reflectance.** ((n − 1)/(n + 1))² = 0.04 for n = 1.5; transmitted 96 %.
* **Step-index fibre** n₁ = 1.48, n₂ = 1.46: NA² = n₁² − n₂² = 0.0588, NA between 0.2424 and 0.2425.
* **Ray matrices.** Free space T(d) = [[1, d], [0, 1]] and thin lens L(f) = [[1, 0], [−1/f, 1]] have determinant 1;
  the system T(v)·L(f)·T(u) has B = u + v − uv/f, which vanishes exactly when 1/u + 1/v = 1/f (imaging).
* **Lagrange invariant.** f = 50 mm, object 100 mm high at 2 m, stop of radius 12.5 mm at the lens:
  H = ȳu = 100 · 12.5/2000 = 0.625 mm at the object, and the same at the image.
* **Atmospheric refraction.** dn/dh = −4·10⁻⁸ m⁻¹ bends a horizontal ray with radius 1/(4·10⁻⁸) = 2.5·10⁷ m,
  about four Earth radii: the "4/3 Earth" effective radius 1/(1/R − 1/(4R)) = 4R/3.
-/

namespace WikiPhysics.RayOptics

theorem snell_30 : Real.sin (Real.pi / 6) / 1.5 = 1 / 3 := by
  rw [Real.sin_pi_div_six]; norm_num

theorem reflectance : (((1.5 : ℝ) - 1) / (1.5 + 1)) ^ 2 = 0.04 ∧ 1 - (0.04 : ℝ) = 0.96 := by
  constructor <;> norm_num

theorem fibre_NA : (1.48 : ℝ) ^ 2 - 1.46 ^ 2 = 0.0588 ∧
    (0.2424 : ℝ) < Real.sqrt 0.0588 ∧ Real.sqrt 0.0588 < 0.2425 := by
  refine ⟨by norm_num, ?_, ?_⟩
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- Determinants of the elementary ray matrices. -/
theorem det_free (d : ℝ) : 1 * 1 - d * 0 = (1 : ℝ) := by ring
theorem det_lens (f : ℝ) : 1 * 1 - 0 * (-1 / f) = (1 : ℝ) := by ring

/-- B element of T(v)·L(f)·T(u): u + v − uv/f = uv·(1/u + 1/v − 1/f). -/
theorem imaging_identity (u v f : ℝ) (hu : u ≠ 0) (hv : v ≠ 0) :
    u + v - u * v / f = u * v * (1 / u + 1 / v - 1 / f) := by
  first | (field_simp; ring) | field_simp | ring_nf

/-- Imaging (B = 0) ⇔ thin-lens equation. -/
theorem imaging (u v f : ℝ) (hu : u ≠ 0) (hv : v ≠ 0) :
    u + v - u * v / f = 0 ↔ 1 / u + 1 / v - 1 / f = 0 := by
  rw [imaging_identity u v f hu hv]
  constructor
  · intro h
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero hu hv)
  · intro h
    rw [h, mul_zero]

theorem lagrange : (100 : ℝ) * (12.5 / 2000) = 0.625 ∧
    (100 * (-(1 / (1 / 50 - 1 / 2000)) / 2000)) * (-(12.5 : ℝ) / (1 / (1 / 50 - 1 / 2000))) = 0.625 := by
  constructor <;> norm_num

theorem four_thirds_earth (R : ℝ) (hR : 0 < R) : 1 / (1 / R - 1 / (4 * R)) = 4 * R / 3 := by
  have hR' : R ≠ 0 := ne_of_gt hR
  have h : 1 / R - 1 / (4 * R) = 3 / (4 * R) := by
    first | (field_simp; ring) | field_simp | ring_nf
  rw [h]
  first | (field_simp; ring) | field_simp | ring_nf

theorem bending_radius : 1 / (4e-8 : ℝ) = 2.5e7 := by norm_num

end WikiPhysics.RayOptics
