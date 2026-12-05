import WikiPhysics.Basic

/-!
# Impact (mechanics)

Checks for the Hebrew article "התנגשות (מכניקה)":

* a one-dimensional collision with coefficient of restitution e:
  the outgoing velocities conserve momentum, separate at `e` times the approach speed, and the kinetic
  energy lost is exactly `½ μ (1 − e²)(u₁ − u₂)²` with `μ = m₁m₂/(m₁+m₂)`;
* in such a collision the struck body (initially at rest) speeds up — "both bodies decelerate" is false;
* impulse: a force pulse of half-sine shape `F₀ sin(πt/τ)` has impulse `2F₀τ/π`, so for a fixed impulse
  the peak force falls as `1/τ`;
* constant deceleration over a stopping distance s: `a = v²/2s`; 50 km/h over 0.6 m is 16–17 g;
* packaging: a drop from h onto a cushion of thickness s at constant deceleration gives `a/g = h/s`.
-/

namespace WikiPhysics.Impact

/-- Outgoing velocities. -/
noncomputable def v1 (m1 m2 u1 u2 e : ℝ) : ℝ := (m1 * u1 + m2 * u2 + m2 * e * (u2 - u1)) / (m1 + m2)
noncomputable def v2 (m1 m2 u1 u2 e : ℝ) : ℝ := (m1 * u1 + m2 * u2 + m1 * e * (u1 - u2)) / (m1 + m2)

theorem momentum (m1 m2 u1 u2 e : ℝ) (hm : m1 + m2 ≠ 0) :
    m1 * v1 m1 m2 u1 u2 e + m2 * v2 m1 m2 u1 u2 e = m1 * u1 + m2 * u2 := by
  unfold v1 v2; field_simp <;> ring

theorem restitution (m1 m2 u1 u2 e : ℝ) (hm : m1 + m2 ≠ 0) :
    v2 m1 m2 u1 u2 e - v1 m1 m2 u1 u2 e = e * (u1 - u2) := by
  unfold v1 v2; field_simp <;> ring

theorem energy_loss (m1 m2 u1 u2 e : ℝ) (hm : m1 + m2 ≠ 0) :
    (m1 * u1 ^ 2 / 2 + m2 * u2 ^ 2 / 2) -
      (m1 * v1 m1 m2 u1 u2 e ^ 2 / 2 + m2 * v2 m1 m2 u1 u2 e ^ 2 / 2) =
      m1 * m2 / (m1 + m2) * (1 - e ^ 2) * (u1 - u2) ^ 2 / 2 := by
  unfold v1 v2; field_simp <;> ring

/-- A target at rest is pushed forward whenever `e ≥ 0` and the projectile approaches. -/
theorem target_speeds_up (m1 m2 u1 e : ℝ) (h1 : 0 < m1) (h2 : 0 < m2) (hu : 0 < u1) (he : 0 ≤ e) :
    0 < v2 m1 m2 u1 0 e := by
  unfold v2
  apply div_pos _ (by linarith)
  nlinarith [mul_nonneg (mul_nonneg h1.le he) hu.le]

theorem half_sine_impulse (F0 τ : ℝ) (hτ : 0 < τ) :
    ∫ t in (0 : ℝ)..τ, F0 * Real.sin (Real.pi * t / τ) = 2 * F0 * τ / Real.pi := by
  have hπ := Real.pi_pos
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) τ,
      HasDerivAt (fun t => -(F0 * τ / Real.pi) * Real.cos (Real.pi * t / τ))
        (F0 * Real.sin (Real.pi * t / τ)) t := by
    intro t _
    have := ((((hasDerivAt_id' t).const_mul Real.pi).div_const τ).cos).const_mul (-(F0 * τ / Real.pi))
    refine this.congr_deriv ?_
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (by apply Continuous.intervalIntegrable; fun_prop)]
  have : Real.pi * τ / τ = Real.pi := by field_simp
  simp only [this, mul_zero, zero_div, Real.cos_pi, Real.cos_zero]
  ring

theorem peak_from_impulse (J τ : ℝ) (hπ : Real.pi ≠ 0) (hτ : τ ≠ 0) :
    2 * (J * Real.pi / (2 * τ)) * τ / Real.pi = J := by
  field_simp

theorem crumple_50kmh : (16 : ℝ) < (50 / 3.6) ^ 2 / (2 * 0.6) / 9.80665 ∧
    (50 / 3.6 : ℝ) ^ 2 / (2 * 0.6) / 9.80665 < 17 := by
  norm_num

/-- Drop from h onto a cushion of thickness s: `v² = 2gh`, `a = v²/(2s)`, so `a/g = h/s`. -/
theorem packaging (g h s : ℝ) (hg : g ≠ 0) (hs : s ≠ 0) : (2 * g * h) / (2 * s) / g = h / s := by
  field_simp

end WikiPhysics.Impact
