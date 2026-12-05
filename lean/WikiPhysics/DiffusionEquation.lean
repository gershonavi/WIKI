import WikiPhysics.Basic

/-!
# משוואת הדיפוזיה — the Gaussian kernel, Fourier modes and random walks

* `g(x) = exp(−c x²)` has `g' = −2c x g` and `g'' = (4c²x² − 2c) g`.
* For the heat kernel `φ = (4πDt)^{−1/2} exp(−x²/(4Dt))`:
  `∂ₜφ/φ = −1/(2t) + x²/(4Dt²)` and `D ∂ₓₓφ/φ = D(4c²x² − 2c)` with `c = 1/(4Dt)` — equal.
* A Fourier mode `e^{−Dk²t} sin(kx)` solves `∂ₜφ = D ∂ₓₓφ`.
* Random walk: `n` steps of `±a` give `⟨x²⟩ = n a²`; with `D = a²/(2τ)` and `t = nτ`, `⟨x²⟩ = 2Dt`.
* Oxygen in water (`D ≈ 2·10⁻⁹ m²/s`): `L²/(2D)` is 250 s for 1 mm but ≈ 8 years for 1 m.
-/

namespace WikiPhysics.DiffusionEquation
open WikiPhysics

theorem gauss_d1 (c x : ℝ) :
    HasDerivAt (fun y => Real.exp (-c * y ^ 2)) (Real.exp (-c * x ^ 2) * (-2 * c * x)) x := by
  have h := ((hasDerivAt_pow 2 x).const_mul (-c)).exp
  refine h.congr_deriv ?_
  push_cast; ring

theorem gauss_d2 (c x : ℝ) :
    HasDerivAt (fun y => Real.exp (-c * y ^ 2) * (-2 * c * y))
      ((4 * c ^ 2 * x ^ 2 - 2 * c) * Real.exp (-c * x ^ 2)) x := by
  have h1 := gauss_d1 c x
  have h2 : HasDerivAt (fun y => -2 * c * y) (-2 * c) x := by
    simpa using (hasDerivAt_id' x).const_mul (-2 * c)
  refine (h1.mul h2).congr_deriv ?_
  ring

/-- The heat kernel satisfies the diffusion equation (log-derivative form). -/
theorem kernel_identity (D t x : ℝ) (hD : D ≠ 0) (ht : t ≠ 0) :
    -1 / (2 * t) + x ^ 2 / (4 * D * t ^ 2) =
      D * (4 * (1 / (4 * D * t)) ^ 2 * x ^ 2 - 2 * (1 / (4 * D * t))) := by
  field_simp <;> ring

/-- A decaying Fourier mode solves the diffusion equation. -/
theorem fourier_mode (D k x t : ℝ) :
    HasDerivAt (fun s => Real.exp (-D * k ^ 2 * s) * Real.sin (k * x))
      (D * (-(k ^ 2) * (Real.exp (-D * k ^ 2 * t) * Real.sin (k * x)))) t := by
  have h := (((hasDerivAt_id' t).const_mul (-D * k ^ 2)).exp).mul_const (Real.sin (k * x))
  refine h.congr_deriv ?_
  ring

theorem sin_second (k x : ℝ) :
    HasDerivAt (fun y => k * Real.cos (k * y)) (-(k ^ 2) * Real.sin (k * x)) x := by
  have h := (((hasDerivAt_id' x).const_mul k).cos).const_mul k
  refine h.congr_deriv ?_
  ring

/-- Random walk: `n a² = 2 (a²/(2τ)) (n τ)`. -/
theorem random_walk (n a τ : ℝ) (hτ : τ ≠ 0) : n * a ^ 2 = 2 * (a ^ 2 / (2 * τ)) * (n * τ) := by
  field_simp <;> ring

/-- Diffusion times for oxygen in water. -/
theorem oxygen_mm : (1e-3 : ℝ) ^ 2 / (2 * 2e-9) = 250 := by norm_num

theorem oxygen_m : (7.9 : ℝ) < (1 : ℝ) ^ 2 / (2 * 2e-9) / 3.15576e7 ∧
    ((1 : ℝ) ^ 2 / (2 * 2e-9) / 3.15576e7 : ℝ) < 8.0 := by
  constructor <;> norm_num

end WikiPhysics.DiffusionEquation
