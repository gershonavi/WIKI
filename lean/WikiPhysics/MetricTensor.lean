import WikiPhysics.Basic

/-!
# Metric tensor (טנזור מטרי)

Checks of the worked examples of the article.

* **Transformation law** `G' = Jᵀ G J` for Cartesian → polar coordinates: with
  `J = [[cos θ, −r sin θ], [sin θ, r cos θ]]` and `G = I` one gets `G' = diag(1, r²)`
  (proved symbolically, using `sin² + cos² = 1`).
* **Invariance of `ds²`** in the numeric example: at `r = 2`, `θ = π/2` the displacement
  `(dr, dθ) = (0.1, 0.05)` corresponds to `(dx, dy) = (−0.1, 0.1)` and both give
  `ds² = 0.02`.
* **Raising and lowering** with `g = diag(1, 4)` (polar coordinates at `r = 2`):
  `v = (3, 1)` lowers to `(3, 4)`, raising gives back `(3, 1)`, and `g(v, v) = 13`.
* A non-diagonal 2×2 example: `g = [[2, 1], [1, 1]]` has inverse `[[1, −1], [−1, 2]]`.
* **Spherical coordinates**: `det g = r⁴ sin² θ`, so `√det g = r² sin θ` for `0 ≤ sin θ`.
* **Proper time** of the travelling twin: `10 · √(1 − 0.6²) = 8` years.
* **Minkowski interval**: `Δt = 5 s`, `Δx = 3 light-seconds` gives `−c²Δτ²`
  with `Δτ = 4 s`.

**Experimental axiom**: the Pound–Rebka experiment (1960), the gravitational frequency
shift over the 22.5 m Harvard tower, combined up/down measurement
`(5.13 ± 0.51) × 10⁻¹⁵` (the published value and bar, as quoted from memory of
Pound & Rebka, PRL 4, 337). The prediction of the weak-field metric
`g_tt = −(1 + 2Φ/c²)` is `2 g h / c²` with `g = 9.8 m/s²`, `h = 22.5 m`; we prove it lies in
the bar. The value of the local `g` is rounded (our input, not a measurement in the file).
-/

namespace WikiPhysics.MetricTensor

open WikiPhysics Real

/-- 2×2 symmetric matrix as three entries `(a, b; b, d)`, and the product `Jᵀ G J`
written out entrywise for `J = (p q; s t)`. -/
def pull11 (a b d p s : ℝ) : ℝ := a * p ^ 2 + 2 * b * p * s + d * s ^ 2
def pull12 (a b d p q s t : ℝ) : ℝ := a * p * q + b * (p * t + s * q) + d * s * t
def pull22 (a b d q t : ℝ) : ℝ := a * q ^ 2 + 2 * b * q * t + d * t ^ 2

/-- Cartesian → polar: `g_rr = 1`. -/
theorem polar_grr (θ : ℝ) : pull11 1 0 1 (cos θ) (sin θ) = 1 := by
  unfold pull11; linear_combination sin_sq_add_cos_sq θ

/-- Cartesian → polar: `g_rθ = 0`. -/
theorem polar_grt (r θ : ℝ) : pull12 1 0 1 (cos θ) (-(r * sin θ)) (sin θ) (r * cos θ) = 0 := by
  unfold pull12; ring

/-- Cartesian → polar: `g_θθ = r²`. -/
theorem polar_gtt (r θ : ℝ) : pull22 1 0 1 (-(r * sin θ)) (r * cos θ) = r ^ 2 := by
  unfold pull22
  have h := sin_sq_add_cos_sq θ
  linear_combination r ^ 2 * h

/-- Numeric invariance check at `r = 2`, `θ = π/2`. -/
theorem ds2_polar : (0.1 : ℝ) ^ 2 + 2 ^ 2 * (0.05 : ℝ) ^ 2 = 0.02 := by norm_num
theorem ds2_cart : (-0.1 : ℝ) ^ 2 + (0.1 : ℝ) ^ 2 = 0.02 := by norm_num
theorem dx_value : cos (π / 2) * (0.1 : ℝ) - 2 * sin (π / 2) * 0.05 = -0.1 := by
  rw [cos_pi_div_two, sin_pi_div_two]; norm_num
theorem dy_value : sin (π / 2) * (0.1 : ℝ) + 2 * cos (π / 2) * 0.05 = 0.1 := by
  rw [cos_pi_div_two, sin_pi_div_two]; norm_num

/-- Lowering and raising with `g = diag(1, 4)`. -/
theorem lower_example : ((1 : ℝ) * 3, (4 : ℝ) * 1) = (3, 4) := by norm_num
theorem raise_example : ((1 : ℝ) * 3, (1 / 4 : ℝ) * 4) = (3, 1) := by norm_num
theorem norm_example : (1 : ℝ) * 3 ^ 2 + 4 * 1 ^ 2 = 13 := by norm_num

/-- `[[2,1],[1,1]] · [[1,−1],[−1,2]] = I`. -/
theorem inverse_example :
    (2 * 1 + 1 * (-1) : ℝ) = 1 ∧ (2 * (-1) + 1 * 2 : ℝ) = 0 ∧
    (1 * 1 + 1 * (-1) : ℝ) = 0 ∧ (1 * (-1) + 1 * 2 : ℝ) = 1 := by norm_num

/-- Spherical coordinates: `det diag(1, r², r² sin² θ) = r⁴ sin² θ`. -/
theorem spherical_det (r θ : ℝ) : 1 * r ^ 2 * (r ^ 2 * sin θ ^ 2) = (r ^ 2 * sin θ) ^ 2 := by ring

theorem spherical_sqrt_det (r θ : ℝ) (h : 0 ≤ sin θ) :
    Real.sqrt (1 * r ^ 2 * (r ^ 2 * sin θ ^ 2)) = r ^ 2 * sin θ := by
  rw [spherical_det]; exact Real.sqrt_sq (mul_nonneg (sq_nonneg r) h)

/-- Travelling twin: `10 √(1 − 0.6²) = 8`. -/
theorem twin_proper_time : 10 * Real.sqrt (1 - (0.6 : ℝ) ^ 2) = 8 := by
  have : (1 - (0.6 : ℝ) ^ 2) = 0.8 ^ 2 := by norm_num
  rw [this, Real.sqrt_sq (by norm_num)]; norm_num

/-- Minkowski interval in units c = 1 light-second per second: `−5² + 3² = −4²`. -/
theorem interval_example : -(5 : ℝ) ^ 2 + 3 ^ 2 = -(4 : ℝ) ^ 2 := by norm_num

/-! ## Pound–Rebka -/

/-- Weak-field prediction of the combined (up + down) fractional shift, `2 g h / c²`. -/
noncomputable def poundRebkaPred : ℝ := 2 * 9.8 * 22.5 / c ^ 2

/-- Measured combined fractional shift (Pound & Rebka 1960). -/
axiom poundRebkaMeas : ℝ
/-- Published: `(5.13 ± 0.51) × 10⁻¹⁵`. -/
axiom poundRebkaMeas_bar : (pm 5.13e-15 0.51e-15).mem poundRebkaMeas

theorem poundRebka_within_error_bar : (pm 5.13e-15 0.51e-15).mem poundRebkaPred := by
  unfold poundRebkaPred pm Bar.mem c
  constructor <;> norm_num

/-- A metric without the `Φ/c²` term in `g_tt` (flat spacetime) predicts no shift,
which lies outside the bar. -/
theorem flat_outside_error_bar : ¬ (pm 5.13e-15 0.51e-15).mem 0 := by
  unfold pm Bar.mem; norm_num

end WikiPhysics.MetricTensor
