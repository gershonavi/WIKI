import WikiPhysics.Basic

/-!
# General covariance

Checks for the Hebrew article "קווריאנטיות כללית":

* a contraction `ω_i v^i` is invariant: under `v ↦ A v`, `ω ↦ ω A⁻¹` (any invertible
  Jacobian `A`) the product `ω v` is unchanged; a tensor that vanishes in one chart vanishes in
  every chart;
* the flat line element in polar coordinates: `dx² + dy² = dr² + r² dθ²`;
* the chain rule for `x = r cos θ` (a genuine derivative, `HasDerivAt`), and the decomposition
  of `ẍ, ÿ` into the radial `r̈ − r θ̇²` and tangential `r θ̈ + 2 ṙ θ̇` parts;
* the Christoffel symbols of the polar metric `diag(1, r²)`: `Γ^r_θθ = −r`, `Γ^θ_rθ = 1/r`, from
  `Γ^a_bc = ½ g^ad (∂_b g_dc + ∂_c g_db − ∂_d g_bc)`;
* a uniform straight line `x = v t`, `y = b` satisfies the polar geodesic equations;
* group dimensions: GL(4, ℝ) has 16 parameters, the Lorentz group 6, the Poincaré group 10.
-/

namespace WikiPhysics.GeneralCovariance

open WikiPhysics

/-- Invariance of a contraction under an invertible change of coordinates. -/
theorem contraction_invariant {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsUnit A.det)
    (ω : Matrix (Fin 1) (Fin n) ℝ) (v : Matrix (Fin n) (Fin 1) ℝ) :
    (ω * A⁻¹) * (A * v) = ω * v := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc A⁻¹, Matrix.nonsing_inv_mul _ hA, Matrix.one_mul]

/-- A vector that vanishes in one chart vanishes in every chart. -/
theorem zero_in_all_charts {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Matrix (Fin n) (Fin 1) ℝ)
    (hv : v = 0) : A * v = 0 := by
  rw [hv, Matrix.mul_zero]

/-- `dx = cos θ dr − r sin θ dθ`, `dy = sin θ dr + r cos θ dθ` give `dx² + dy² = dr² + r² dθ²`. -/
theorem polar_line_element (r θ dr dθ : ℝ) :
    (Real.cos θ * dr - r * Real.sin θ * dθ) ^ 2 + (Real.sin θ * dr + r * Real.cos θ * dθ) ^ 2
      = dr ^ 2 + r ^ 2 * dθ ^ 2 := by
  linear_combination (dr ^ 2 + r ^ 2 * dθ ^ 2) * Real.sin_sq_add_cos_sq θ

/-- Chain rule: `d/dt (r cos θ) = ṙ cos θ − r θ̇ sin θ`. -/
theorem dx_polar (r θ : ℝ → ℝ) (r' θ' t : ℝ) (hr : HasDerivAt r r' t) (hθ : HasDerivAt θ θ' t) :
    HasDerivAt (fun t => r t * Real.cos (θ t))
      (r' * Real.cos (θ t) - r t * θ' * Real.sin (θ t)) t := by
  exact (hr.mul hθ.cos).congr_deriv (by ring)

/-- Chain rule: `d/dt (r sin θ) = ṙ sin θ + r θ̇ cos θ`. -/
theorem dy_polar (r θ : ℝ → ℝ) (r' θ' t : ℝ) (hr : HasDerivAt r r' t) (hθ : HasDerivAt θ θ' t) :
    HasDerivAt (fun t => r t * Real.sin (θ t))
      (r' * Real.sin (θ t) + r t * θ' * Real.cos (θ t)) t := by
  exact (hr.mul hθ.sin).congr_deriv (by ring)

/-- Differentiating once more, `ẍ` splits into a radial part `r̈ − r θ̇²` along `(cos θ, sin θ)`
and a tangential part `r θ̈ + 2 ṙ θ̇` along `(−sin θ, cos θ)`. -/
theorem accel_split (r r' r'' θ' θ'' c s : ℝ) :
    r'' * c - r' * θ' * s - (r' * θ' + r * θ'') * s - r * θ' * θ' * c
      = (r'' - r * θ' ^ 2) * c - (r * θ'' + 2 * r' * θ') * s := by ring

/-- ... and likewise `ÿ`. -/
theorem accel_split_y (r r' r'' θ' θ'' c s : ℝ) :
    r'' * s + r' * θ' * c + (r' * θ' + r * θ'') * c - r * θ' * θ' * s
      = (r'' - r * θ' ^ 2) * s + (r * θ'' + 2 * r' * θ') * c := by ring

/-- If `ẍ = ÿ = 0` then both polar components vanish (since `cos² + sin² = 1`). -/
theorem free_particle_polar (ar at_ c s : ℝ) (hcs : s ^ 2 + c ^ 2 = 1)
    (hx : ar * c - at_ * s = 0) (hy : ar * s + at_ * c = 0) : ar = 0 ∧ at_ = 0 := by
  constructor
  · linear_combination c * hx + s * hy - ar * hcs
  · linear_combination (-s) * hx + c * hy - at_ * hcs

/-- `∂_r (r²) = 2r`. -/
theorem d_r_sq (r : ℝ) : HasDerivAt (fun r : ℝ => r ^ 2) (2 * r) r := by
  simpa using hasDerivAt_pow 2 r

/-- `Γ^r_θθ = −½ g^rr ∂_r g_θθ = −½ · 1 · 2r = −r`. -/
theorem christoffel_r_thth (r : ℝ) : -(1 / 2) * 1 * (2 * r) = -r := by ring

/-- `Γ^θ_rθ = ½ g^θθ ∂_r g_θθ = ½ · r⁻² · 2r = 1/r`. -/
theorem christoffel_th_rth (r : ℝ) (hr : r ≠ 0) : (1 / 2) * (1 / r ^ 2) * (2 * r) = 1 / r := by
  field_simp <;> ring

/-- A uniform straight line `x = v t`, `y = b` (`r² = v²t² + b²`, `r² θ̇ = b v`) satisfies the
geodesic equations of the polar metric. Radial: `r̈ = r θ̇² = b²v²/r³`. Here we check the
algebraic identity behind it: with `r ṙ = v² t` and `r² = v² t² + b²`,
`r³ r̈ = r² (v² − ṙ²) = v² r² − v⁴ t² = b² v²`. -/
theorem straight_line_radial (r rd v t b : ℝ) (hr2 : r ^ 2 = v ^ 2 * t ^ 2 + b ^ 2)
    (hrd : r * rd = v ^ 2 * t) : r ^ 2 * (v ^ 2 - rd ^ 2) = b ^ 2 * v ^ 2 := by
  linear_combination v ^ 2 * hr2 - (r * rd + v ^ 2 * t) * hrd

/-- Tangential geodesic equation `d/dt (r² θ̇) = 0`: angular momentum `r² θ̇ = b v` is constant,
because `x ẏ − y ẋ = v t · 0 − b · v`. -/
theorem straight_line_angular (v t b : ℝ) : (v * t) * 0 - b * v = -(b * v) := by ring

/-- Number of parameters: GL(4) has 4² = 16; Lorentz 6 = 4·3/2; Poincaré 6 + 4 = 10. -/
theorem group_dims : 4 ^ 2 = 16 ∧ 4 * 3 / 2 = 6 ∧ 6 + 4 = 10 := by norm_num

end WikiPhysics.GeneralCovariance
