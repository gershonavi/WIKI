import WikiPhysics.Basic

/-!
# Covariant derivative (נגזרת קווריאנטית)

Exact statements:
* `polar_r`, `polar_theta`: for the constant field `e_x` in polar coordinates, `V^r = cos θ`, `V^θ = -sin θ / r`,
  the angular covariant derivative vanishes in both components (with `Γ^r_θθ = -r`, `Γ^θ_θr = 1/r`);
* `latitude_transport`: `V^θ = cos(φ cos θ)`, `V^φ = -sin(φ cos θ)/sin θ` solves the parallel-transport equations
  along a latitude circle of the unit sphere; `latitude_60`: at polar angle 60° the arrow comes back reversed;
* `gauge_covariance`: `D' ψ' = e^{iα} D ψ` in one dimension.

Experiment (one axiom):
* `gpb` with `gpb_bar`: geodetic drift measured by Gravity Probe B, 6601.8 ± 18.3 mas/yr
  (Everitt et al., PRL 106, 221101, 2011; published 1σ bar, magnitude only).
* `geodetic_within_error_bar`: the leading formula `(3/2) v³/(c² r)` for a circular orbit with `GM = 3.986004e14` and
  semi-major axis 7027.4 km (value listed in the English Wikipedia article on the mission) is inside the bar.

Not proved here: the Levi-Civita formula, the transport equation in the Schwarzschild metric (its result is used as
input), the oblateness and solar corrections.
-/

namespace WikiPhysics.CovariantDerivative

noncomputable section

open Real

theorem polar_r (r t : ℝ) (hr : r ≠ 0) :
    ∃ d, HasDerivAt (fun t => cos t) d t ∧ d + (-r) * (-(sin t) / r) = 0 := by
  refine ⟨_, hasDerivAt_cos t, ?_⟩
  field_simp
  ring

theorem polar_theta (r t : ℝ) :
    ∃ d, HasDerivAt (fun t => -(sin t) / r) d t ∧ d + 1 / r * cos t = 0 := by
  refine ⟨_, ((hasDerivAt_sin t).neg).div_const r, ?_⟩
  ring

/-- `s = sin θ`, `k = cos θ` are constants on a latitude circle. -/
theorem latitude_transport (s k p : ℝ) (hs : s ≠ 0) :
    HasDerivAt (fun p => cos (k * p)) (s * k * (-(sin (k * p)) / s)) p ∧
    HasDerivAt (fun p => -(sin (k * p)) / s) (-(k / s) * cos (k * p)) p := by
  have h0 : HasDerivAt (fun p : ℝ => k * p) k p := by
    simpa using (hasDerivAt_id p).const_mul k
  constructor
  · convert h0.cos using 1
    field_simp
  · convert (h0.sin.neg).div_const s using 1
    ring

theorem latitude_60 : cos (1 / 2 * (2 * π)) = -1 ∧ sin (1 / 2 * (2 * π)) = 0 := by
  have h : 1 / 2 * (2 * π) = π := by ring
  rw [h]
  exact ⟨cos_pi, sin_pi⟩

/-- one-dimensional gauge covariance; `dψ`, `dα` are the derivatives at the point. -/
theorem gauge_covariance (E ψ dψ A dα e : ℂ) (he : e ≠ 0) :
    (E * dψ + Complex.I * dα * E * ψ) + Complex.I * e * (A - dα / e) * (E * ψ) =
      E * (dψ + Complex.I * e * A * ψ) := by
  field_simp
  ring

/-! ## Gravity Probe B -/

/-- magnitude of the measured geodetic drift, milliarcseconds per year -/
axiom gpb : ℝ
axiom gpb_bar : (pm 6601.8 18.3).mem gpb

/-- orbital speed, m/s -/
def v : ℝ := √(3.986004e14 / 7.0274e6)

lemma v_bounds : (7531 : ℝ) < v ∧ v < (7532 : ℝ) := by
  unfold v
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- `(3/2)/(c² r)` times seconds per Julian year times `648000000` (mas in π radians) -/
def K : ℝ := 3 / 2 / (299792458 ^ 2 * 7.0274e6) * 3.15576e7 * 648000000

lemma K_bounds : (4.856e-8 : ℝ) < K ∧ K < (4.857e-8 : ℝ) := by
  unfold K
  constructor <;> norm_num

/-- drift in mas/yr -/
def drift : ℝ := K * v ^ 3 / π

theorem geodetic_within_error_bar : (pm 6601.8 18.3).mem drift := by
  obtain ⟨v1, v2⟩ := v_bounds
  obtain ⟨k1, k2⟩ := K_bounds
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have c1 : (7531 : ℝ) ^ 3 < v ^ 3 := by gcongr
  have c2 : v ^ 3 < (7532 : ℝ) ^ 3 := by
    have : (0 : ℝ) < v := by linarith
    gcongr
  have kp : (0 : ℝ) < K := by linarith [show (0 : ℝ) < 4.856e-8 by norm_num]
  have m1 : (4.856e-8 : ℝ) * 7531 ^ 3 < K * v ^ 3 := by
    apply mul_lt_mul'' k1 c1 <;> norm_num
  have m2 : K * v ^ 3 < (4.857e-8 : ℝ) * 7532 ^ 3 := by
    apply mul_lt_mul'' k2 c2 kp.le
    have : (0 : ℝ) < v := by linarith
    positivity
  have n1 : (20741 : ℝ) < 4.856e-8 * 7531 ^ 3 := by norm_num
  have n2 : (4.857e-8 : ℝ) * 7532 ^ 3 < 20754 := by norm_num
  constructor
  · show (6601.8 - 18.3 : ℝ) ≤ K * v ^ 3 / π
    rw [le_div_iff₀ Real.pi_pos]
    nlinarith
  · show K * v ^ 3 / π ≤ (6601.8 + 18.3 : ℝ)
    rw [div_le_iff₀ Real.pi_pos]
    nlinarith

end

end WikiPhysics.CovariantDerivative
