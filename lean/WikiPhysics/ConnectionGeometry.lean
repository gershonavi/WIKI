import Mathlib

/-!
# Connection (differential geometry) — קשר (גאומטריה דיפרנציאלית)

* `christoffel_sphere`: the two Christoffel symbols of the unit sphere from ∂_θ sin²θ = 2 sinθ cosθ.
* `transport_solution`: u = cos(cφ), w = −sin(cφ) solves u′ = c·w, w′ = −c·u, and keeps u² + w² = 1.
* `cap_60`: the net rotation 360°(1 − √3/2) at latitude 60° is between 48.2° and 48.3°.
* `octant`: 4π/8 = π/2.
* `gauge_invariance`: the abelian covariant derivative transforms like ψ (derivatives as formal symbols).
* `geodetic_within_error_bar`: the general-relativistic rate 1.5·GM·v/(c²r²) for the Gravity Probe B orbit.

One experimental axiom: the measured geodetic drift 6601.8 ± 18.3 mas/yr (Everitt et al. 2011,
arXiv:1105.3456, published bar). `flat_space_excluded`: zero drift is excluded.
The formula for the geodetic rate is quoted, not derived; Earth's oblateness and the solar contribution are ignored.
-/

namespace WikiPhysics.ConnectionGeometry

noncomputable section

open Real

theorem christoffel_sphere (t : ℝ) (h : Real.sin t ≠ 0) :
    -(1 / 2) * (2 * Real.sin t * Real.cos t) = -(Real.sin t * Real.cos t) ∧
      1 / (2 * Real.sin t ^ 2) * (2 * Real.sin t * Real.cos t) = Real.cos t / Real.sin t := by
  constructor
  · ring
  · first | (field_simp; ring) | field_simp

theorem transport_solution (c x : ℝ) :
    HasDerivAt (fun s => Real.cos (c * s)) (c * -Real.sin (c * x)) x ∧
      HasDerivAt (fun s => -Real.sin (c * s)) (-(c * Real.cos (c * x))) x ∧
      Real.cos (c * x) ^ 2 + (-Real.sin (c * x)) ^ 2 = 1 := by
  have h0 : HasDerivAt (fun s : ℝ => c * s) c x := by
    simpa using (hasDerivAt_id' x).const_mul c
  refine ⟨?_, ?_, ?_⟩
  · have h := h0.cos
    have e : c * -Real.sin (c * x) = -Real.sin (c * x) * c := by ring
    rw [e]; exact h
  · have h := h0.sin.neg
    have e : -(c * Real.cos (c * x)) = -(Real.cos (c * x) * c) := by ring
    rw [e]; exact h
  · have := Real.sin_sq_add_cos_sq (c * x)
    linear_combination this

theorem cap_60 : (48.2 : ℝ) < 360 * (1 - Real.sqrt 3 / 2) ∧ 360 * (1 - Real.sqrt 3 / 2) < 48.3 := by
  have a : (1.732 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have b : Real.sqrt 3 < 1.7321 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> linarith

theorem octant : 4 * π / 8 = π / 2 := by ring

/-- with ψ' = uψ, dψ' = u(dψ + i·dχ·ψ) and A' = A + dχ, the covariant derivative becomes u·Dψ -/
theorem gauge_invariance (u psi dpsi A dchi i : ℂ) :
    u * (dpsi + i * dchi * psi) - i * (A + dchi) * (u * psi) = u * (dpsi - i * A * psi) := by ring

/-- orbital speed of the satellite, m/s -/
def v : ℝ := Real.sqrt (3.986004e14 / 7.0274e6)

theorem v_bounds : (7531.2 : ℝ) < v ∧ v < 7531.4 := by
  unfold v
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- factor of v in the drift, without 1/π: rad/s → mas/yr -/
def k : ℝ := 1.5 * 3.986004e14 / (299792458 ^ 2 * 7.0274e6 ^ 2) * 3.15576e7 * 180 * 3600000

theorem k_bounds : (2.7547 : ℝ) < k ∧ k < 2.7549 := by
  unfold k; constructor <;> norm_num

/-- geodetic drift in milliarcseconds per year -/
def geodetic : ℝ := k * v / π

theorem geodetic_value : (6600 : ℝ) < geodetic ∧ geodetic < 6608 := by
  obtain ⟨a, b⟩ := v_bounds
  obtain ⟨c, d⟩ := k_bounds
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have l : (2.7547 : ℝ) * 7531.2 < k * v := by nlinarith
  have u : k * v < (2.7549 : ℝ) * 7531.4 := by nlinarith
  unfold geodetic
  constructor
  · rw [lt_div_iff₀ (by linarith)]; linarith
  · rw [div_lt_iff₀ (by linarith)]; linarith

/-- measured geodetic drift (absolute value), mas/yr -/
axiom drift : ℝ
/-- 6601.8 ± 18.3 -/
axiom drift_bar : |drift - 6601.8| ≤ 18.3

theorem geodetic_within_error_bar : |geodetic - 6601.8| ≤ 18.3 := by
  obtain ⟨a, b⟩ := geodetic_value
  rw [abs_le]; constructor <;> linarith

theorem flat_space_excluded : drift ≠ 0 := by
  intro h
  have b := (abs_le.mp drift_bar).1
  rw [h] at b
  linarith

end

end WikiPhysics.ConnectionGeometry
