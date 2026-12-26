import WikiPhysics.Basic

/-!
# Euler–Lagrange equation (משוואות אוילר–לגראנז')

Checks of the worked examples of the article.

* **Harmonic oscillator**: for `L = ½ m ẋ² − ½ k x²` the Euler–Lagrange equation is
  `m ẍ + k x = 0`; `x = A cos(ωt)` has velocity `−Aω sin(ωt)` and acceleration
  `−Aω² cos(ωt)` (derivatives checked with `HasDerivAt`), so it is a solution when `mω² = k`.
* **Pendulum** of length 1 m with `g = 9.81 m/s²`: small-angle period `2π√(l/g)` between
  2.005 and 2.007 s.
* **Atwood machine** with 3 kg and 2 kg: `a = (m₁ − m₂)g/(m₁ + m₂) = 1.962 m/s²`,
  tension `2m₁m₂g/(m₁ + m₂) = 23.544 N`; both satisfy Newton's equations for each mass.
* **String**: `T = 70 N`, `μ = 0.0011 kg/m`: wave speed `√(T/μ)` between 252 and 253 m/s.

**Experimental axiom**: the sidereal year, `365.25636 d`, with a bar `± 0.05 d` that is
*ours* (value quoted from memory; the true precision is far better). The prediction of the
Euler–Lagrange equations for the Kepler problem, `T = 2π√(a³/GM☉)` with `a = 1 au`
(exact, `1.495978707 × 10¹¹ m`) and `GM☉ = 1.32712440018 × 10²⁰ m³/s²` (our quoted input), lies
in the bar (`year_within_error_bar`). The Earth's own mass and the barycentre offset of the
orbit (each a few parts per million) are neglected.
-/

namespace WikiPhysics.EulerLagrange

open WikiPhysics Real

theorem sho_velocity (A ω t : ℝ) :
    HasDerivAt (fun t => A * Real.cos (ω * t)) (-(A * ω * Real.sin (ω * t))) t := by
  have := (((hasDerivAt_id t).const_mul ω).cos).const_mul A
  convert this using 1
  first | (simp; ring) | simp | ring

theorem sho_acceleration (A ω t : ℝ) :
    HasDerivAt (fun t => -(A * ω * Real.sin (ω * t))) (-(A * ω ^ 2 * Real.cos (ω * t))) t := by
  have := ((((hasDerivAt_id t).const_mul ω).sin).const_mul (A * ω)).neg
  convert this using 1
  first | (simp; ring) | simp | ring

theorem sho_solution (m k A ω t : ℝ) (h : m * ω ^ 2 = k) :
    m * (-(A * ω ^ 2 * Real.cos (ω * t))) + k * (A * Real.cos (ω * t)) = 0 := by
  rw [← h]; ring

noncomputable def pendulum : ℝ := 2 * π * Real.sqrt (1 / 9.81)

theorem pendulum_bounds : 2.005 < pendulum ∧ pendulum < 2.007 := by
  have p1 := pi_gt_d4; have p2 := pi_lt_d4
  have s1 : (0.31927 : ℝ) < Real.sqrt (1 / 9.81) := by
    rw [show (0.31927 : ℝ) = Real.sqrt (0.31927 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have s2 : Real.sqrt (1 / 9.81) < 0.31928 := by
    rw [show (0.31928 : ℝ) = Real.sqrt (0.31928 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  unfold pendulum
  constructor <;> nlinarith

theorem atwood : (3 - 2 : ℝ) * 9.81 / (3 + 2) = 1.962 ∧ 2 * 3 * 2 * (9.81 : ℝ) / (3 + 2) = 23.544 ∧
    (3 : ℝ) * 9.81 - 23.544 = 3 * 1.962 ∧ (23.544 : ℝ) - 2 * 9.81 = 2 * 1.962 := by
  norm_num

theorem string_speed : 252 < Real.sqrt (70 / 0.0011) ∧ Real.sqrt (70 / 0.0011) < 253 := by
  constructor
  · rw [show (252 : ℝ) = Real.sqrt (252 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [show (253 : ℝ) = Real.sqrt (253 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-! ## Kepler problem: the sidereal year -/

noncomputable def yearPred : ℝ := 2 * π * Real.sqrt ((1.495978707e11) ^ 3 / 1.32712440018e20) / 86400

axiom siderealYear : ℝ
/-- `365.25636 ± 0.05` days (our bar). -/
axiom siderealYear_bar : (pm 365.25636 0.05).mem siderealYear

theorem year_within_error_bar : (pm 365.25636 0.05).mem yearPred := by
  have p1 := pi_gt_d4; have p2 := pi_lt_d4
  have s1 : (5022642 : ℝ) < Real.sqrt ((1.495978707e11) ^ 3 / 1.32712440018e20) := by
    rw [show (5022642 : ℝ) = Real.sqrt (5022642 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have s2 : Real.sqrt ((1.495978707e11) ^ 3 / 1.32712440018e20) < 5022643 := by
    rw [show (5022643 : ℝ) = Real.sqrt (5022643 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  unfold yearPred pm Bar.mem
  generalize Real.sqrt ((1.495978707e11) ^ 3 / 1.32712440018e20) = s at s1 s2
  constructor
  · rw [le_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_le_iff₀ (by norm_num)]; nlinarith

end WikiPhysics.EulerLagrange
