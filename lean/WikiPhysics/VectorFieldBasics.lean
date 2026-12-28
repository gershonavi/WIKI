import Mathlib

/-!
# Vector field — שדה וקטורי

* `rotation_curve`: (r cos t, r sin t) is an integral curve of (−y, x).
* `saddle_curve`, `saddle_invariant`: (x₀eᵗ, y₀e⁻ᵗ) is an integral curve of (x, −y), and xy is constant.
* `blow_up`: x₀/(1 − x₀t) solves x' = x².
* `work_*`: the four line integrals from (0,0) to (1,1) along y = x and y = x².
* `vortex_circulation`: the circulation of (−y, x)/r² around the unit circle is 2π.
* `polar_components`: r·r' = 0 and θ' = (x·x − y·(−y))/r² = 1 for the rotation field.
* `translate_rotate`: rotating (s, 0) and subtracting (s, 0).
* `square_field`: (x + iy)² has components x² − y² and 2xy.

No experimental axiom: this is pure mathematics.
-/

namespace WikiPhysics.VectorFieldBasics

theorem rotation_curve (r t : ℝ) :
    HasDerivAt (fun s => r * Real.cos s) (-(r * Real.sin t)) t ∧ HasDerivAt (fun s => r * Real.sin s) (r * Real.cos t) t := by
  constructor
  · have h := (Real.hasDerivAt_cos t).const_mul r
    convert h using 1; ring
  · exact (Real.hasDerivAt_sin t).const_mul r

theorem saddle_curve (x₀ y₀ t : ℝ) :
    HasDerivAt (fun s => x₀ * Real.exp s) (x₀ * Real.exp t) t ∧
      HasDerivAt (fun s => y₀ * Real.exp (-s)) (-(y₀ * Real.exp (-t))) t := by
  constructor
  · exact (Real.hasDerivAt_exp t).const_mul x₀
  · have h1 : HasDerivAt (fun s : ℝ => -s) (-1) t := by simpa using (hasDerivAt_id t).neg
    have h := ((Real.hasDerivAt_exp (-t)).comp t h1).const_mul y₀
    convert h using 1; ring

theorem saddle_invariant (x₀ y₀ t : ℝ) : (x₀ * Real.exp t) * (y₀ * Real.exp (-t)) = x₀ * y₀ := by
  have h : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
  linear_combination (x₀ * y₀) * h

theorem blow_up (x₀ t : ℝ) (h : 1 - x₀ * t ≠ 0) :
    HasDerivAt (fun s => x₀ / (1 - x₀ * s)) ((x₀ / (1 - x₀ * t)) ^ 2) t := by
  have h1 : HasDerivAt (fun s : ℝ => 1 - x₀ * s) (-x₀) t := by
    simpa using ((hasDerivAt_id t).const_mul x₀).const_sub 1
  have h2 := (hasDerivAt_const t x₀).div h1 h
  convert h2 using 1
  rw [div_pow]; ring

theorem work_gradient_line : ∫ t in (0 : ℝ)..1, (2 * t ^ 2 + t ^ 2) = 1 := by
  have h : (fun t : ℝ => 2 * t ^ 2 + t ^ 2) = fun t => 3 * t ^ 2 := by funext t; ring
  rw [h, intervalIntegral.integral_const_mul, integral_pow]; norm_num

theorem work_gradient_parabola : ∫ t in (0 : ℝ)..1, 4 * t ^ 3 = 1 := by
  rw [intervalIntegral.integral_const_mul, integral_pow]; norm_num

theorem work_rotation_line : ∫ t in (0 : ℝ)..1, (-t + t) = 0 := by simp

theorem work_rotation_parabola : ∫ t in (0 : ℝ)..1, (-t ^ 2 + t * (2 * t)) = 1 / 3 := by
  have h : (fun t : ℝ => -t ^ 2 + t * (2 * t)) = fun t => t ^ 2 := by funext t; ring
  rw [h, integral_pow]; norm_num

theorem vortex_circulation : ∫ t in (0 : ℝ)..(2 * Real.pi), (Real.sin t ^ 2 + Real.cos t ^ 2) = 2 * Real.pi := by
  have h : (fun t : ℝ => Real.sin t ^ 2 + Real.cos t ^ 2) = fun _ => 1 := by funext t; exact Real.sin_sq_add_cos_sq t
  rw [h]; simp

theorem polar_components (x y : ℝ) (h : x ^ 2 + y ^ 2 ≠ 0) :
    x * (-y) + y * x = 0 ∧ (x * x - y * (-y)) / (x ^ 2 + y ^ 2) = 1 := by
  refine ⟨by ring, ?_⟩
  rw [div_eq_one_iff_eq h]; ring

theorem translate_rotate (s t : ℝ) :
    (s * Real.cos t - 0 * Real.sin t - s, s * Real.sin t + 0 * Real.cos t - 0) = (s * (Real.cos t - 1), s * Real.sin t) := by
  rw [Prod.mk.injEq]; constructor <;> ring

theorem square_field (x y : ℝ) :
    ((⟨x, y⟩ : ℂ) ^ 2).re = x ^ 2 - y ^ 2 ∧ ((⟨x, y⟩ : ℂ) ^ 2).im = 2 * x * y := by
  constructor
  · rw [sq, Complex.mul_re]; ring
  · rw [sq, Complex.mul_im]; ring

end WikiPhysics.VectorFieldBasics
