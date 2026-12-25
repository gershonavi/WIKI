import WikiPhysics.Basic

/-!
# Burgers' equation (משוואת בורגרס)

**No experimental axiom.** Burgers' equation is a model equation; the article's numbers
(breaking time of a sine wave, shock formation distance of a loud tone in air) are
evaluations of exact formulas, not comparisons with a measurement. Exact checks:
* Cole–Hopf: if `φ_t = ν φ_xx` (and hence `φ_tx = ν φ_xxx`), then `u = −2ν φ_x/φ` satisfies
  `u_t + u u_x = ν u_xx` (identity in the derivatives of `φ`, `φ ≠ 0`);
* Rankine–Hugoniot for the flux `u²/2`: the shock speed is `(u_L + u_R)/2`;
* Taylor (Bateman) shock: with `T' = (b/2ν)(1 − T²)` (the derivative of `tanh`), the profile
  `u = a − bT` solves the integrated travelling-wave equation
  `ν u' = u²/2 − a u + (a² − b²)/2` (speed `s = a`);
* characteristics of `u₀ = A sin(kx)`: `∂x/∂x₀ = 1 + A k t cos(k x₀)` vanishes first at
  `t_b = 1/(A k)`;
* acoustic example (140 dB = 200 Pa at 1 kHz in air, `β = 1.2`, `c = 343 m/s`,
  `ρ = 1.2 kg/m³`): shock formation distance `ρc³/(2π f β p)` between 32 and 33 m.
-/

namespace WikiPhysics.BurgersEquation

open Real

/-- Cole–Hopf, as an identity in the jet of `φ`. -/
theorem cole_hopf (ν φ φx φxx φxxx : ℝ) (hφ : φ ≠ 0) :
    let φt := ν * φxx
    let φtx := ν * φxxx
    let u := -2 * ν * φx / φ
    let ux := -2 * ν * (φxx / φ - φx ^ 2 / φ ^ 2)
    let uxx := -2 * ν * (φxxx / φ - 3 * φx * φxx / φ ^ 2 + 2 * φx ^ 3 / φ ^ 3)
    let ut := -2 * ν * (φtx / φ - φx * φt / φ ^ 2)
    ut + u * ux - ν * uxx = 0 := by
  intro φt φtx u ux uxx ut
  simp only [φt, φtx, u, ux, uxx, ut]
  field_simp
  ring

/-- Rankine–Hugoniot for `f(u) = u²/2`. -/
theorem shock_speed (uL uR : ℝ) (h : uL ≠ uR) :
    (uL ^ 2 / 2 - uR ^ 2 / 2) / (uL - uR) = (uL + uR) / 2 := by
  have : uL - uR ≠ 0 := sub_ne_zero.mpr h
  field_simp; ring

/-- Taylor shock: `u = a − bT` with `T' = (b/2ν)(1 − T²)`. -/
theorem taylor_shock (a b ν T : ℝ) (hν : ν ≠ 0) :
    ν * (-(b * (b / (2 * ν) * (1 - T ^ 2)))) =
      (a - b * T) ^ 2 / 2 - a * (a - b * T) + (a ^ 2 - b ^ 2) / 2 := by
  field_simp; ring

/-- Breaking: the Jacobian `1 + A k t cos` vanishes at `t_b = 1/(Ak)` where `cos = −1`. -/
theorem breaking_time (A k : ℝ) (hA : 0 < A) (hk : 0 < k) :
    1 + A * k * (1 / (A * k)) * (-1) = 0 := by
  field_simp; ring

theorem no_crossing_before (A k t c : ℝ) (hA : 0 < A) (hk : 0 < k) (ht : 0 ≤ t)
    (htb : t < 1 / (A * k)) (hc : -1 ≤ c) : 0 < 1 + A * k * t * c := by
  have hAk : 0 < A * k := mul_pos hA hk
  have h1 : A * k * t < 1 := by
    rw [lt_div_iff₀ hAk] at htb; linarith
  have h2 : 0 ≤ A * k * t := by positivity
  nlinarith

/-- Shock formation distance of a 200 Pa, 1 kHz tone in air: `ρ c³ / (2π f β p)`. -/
theorem acoustic_shock_distance :
    (32:ℝ) < 1.2 * 343 ^ 3 / (2 * π * 1000 * 1.2 * 200) ∧
      1.2 * 343 ^ 3 / (2 * π * 1000 * 1.2 * 200) < 33 := by
  have h1 := Real.pi_gt_d2
  have h2 := Real.pi_lt_d2
  have hpos : (0:ℝ) < 2 * π * 1000 * 1.2 * 200 := by positivity
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

end WikiPhysics.BurgersEquation
