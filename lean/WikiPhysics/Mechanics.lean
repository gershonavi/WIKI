import WikiPhysics.Basic

/-!
# Mechanics — מכניקה

* `energy_conserved`: if m x″ = −U′(x) then d/dt(½m v² + U(x)) = 0.
* `lever`, `incline`, `range_formula`: worked examples of statics, dynamics and kinematics.
* `pendulum_same_equation`: the Newtonian and Lagrangian equations of the pendulum are equivalent.
* `relativistic_bound`: 1 + β²/2 ≤ γ; `ratio_point_six`: at β = 0.6 the ratio of kinetic energies is 25/18.

**Experimental axiom**: the mean acceleration of free fall at the Earth's surface, 9.82 ± 0.05 m/s²; the central value is the
usual one for a spherical Earth without rotation and the bar is OURS (it covers the effect of rotation, the shape of the Earth and
the Sun's perturbation of the Moon's orbit). `moon_test_within_error_bar`: Newton's Moon test, 4π²r/T² · (r/R)² / (1 + 1/81.3), is in the
bar. `inverse_cube_excluded`: a 1/r³ law is not.

**Not checked:** the principle of least action in general, the trajectories with air drag in the figure.

Also: `wagons` (inelastic collision), `rolling` (rigid body on an incline), `terminal_speed` (square of the terminal speed).
-/

namespace WikiPhysics.Mechanics

noncomputable section

theorem energy_conserved (m : ℝ) (x v a : ℝ → ℝ) (U U' : ℝ → ℝ) (t : ℝ) (hx : HasDerivAt x (v t) t) (hv : HasDerivAt v (a t) t)
    (hU : HasDerivAt U (U' (x t)) (x t)) (newton : m * a t = -U' (x t)) :
    HasDerivAt (fun s => m / 2 * (v s) ^ 2 + U (x s)) 0 t := by
  have h1 := ((hv.pow 2).const_mul (m / 2)).add (hU.comp t hx)
  convert h1 using 1
  have : U' (x t) = -(m * a t) := by linarith
  rw [this]
  push_cast
  ring

theorem lever : |981 * 0.2 / 1.8 - (109 : ℝ)| < 0.001 := by rw [abs_lt]; constructor <;> norm_num

theorem incline : |9.81 * (1 / 2 - 0.2 * 0.8660254) - (3.206 : ℝ)| < 0.001 := by rw [abs_lt]; constructor <;> norm_num

theorem range_formula (v g θ : ℝ) (hg : g ≠ 0) :
    v * Real.cos θ * (2 * v * Real.sin θ / g) = v ^ 2 * Real.sin (2 * θ) / g := by
  rw [Real.sin_two_mul]; ring

theorem returns_to_ground (v g s : ℝ) (hg : g ≠ 0) :
    v * s * (2 * v * s / g) - g / 2 * (2 * v * s / g) ^ 2 = 0 := by
  first | (field_simp; ring) | field_simp

theorem pendulum_same_equation (m l g θ θdd : ℝ) (hm : m ≠ 0) (hl : l ≠ 0) :
    m * l ^ 2 * θdd = -(m * g * l * Real.sin θ) ↔ l * θdd = -(g * Real.sin θ) := by
  constructor
  · intro h
    have h2 : m * l * (l * θdd + g * Real.sin θ) = 0 := by linarith
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact absurd h3 (mul_ne_zero hm hl)
    · linarith
  · intro h
    have : m * l ^ 2 * θdd = m * l * (l * θdd) := by ring
    rw [this, h]; ring

theorem relativistic_bound (b : ℝ) (hb : b ^ 2 < 1) : (1 + b ^ 2 / 2) ^ 2 * (1 - b ^ 2) ≤ 1 := by
  nlinarith [sq_nonneg (b ^ 2), sq_nonneg b, mul_nonneg (sq_nonneg b) (sq_nonneg (b ^ 2))]

theorem ratio_point_six : (1.25 : ℝ) ^ 2 * (1 - 0.6 ^ 2) = 1 ∧ (1.25 - 1) / (0.6 ^ 2 / 2) = (25 / 18 : ℝ) := by norm_num

/-- free-fall acceleration predicted from the Moon; `n` is the power of the force law -/
def moonTest (n : ℕ) : ℝ :=
  4 * Real.pi ^ 2 * 3.84399e8 / (2.3605915e6) ^ 2 * (3.84399e8 / 6.371e6) ^ n / (1 + 1 / 81.3)

axiom g_surface : ℝ
/-- 9.82 ± 0.05 m/s² (our bar) -/
axiom g_surface_bar : (pm 9.82 0.05).mem g_surface

theorem pi_sq : (9.8690 : ℝ) < Real.pi ^ 2 ∧ Real.pi ^ 2 < 9.8697 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  constructor <;> nlinarith

theorem moon_test_within_error_bar : (pm 9.82 0.05).mem (moonTest 2) := by
  obtain ⟨a, b⟩ := pi_sq
  have e : moonTest 2 = Real.pi ^ 2 * (4 * 3.84399e8 / (2.3605915e6) ^ 2 * (3.84399e8 / 6.371e6) ^ 2 / (1 + 1 / 81.3)) := by
    unfold moonTest; ring
  have k1 : (0.9922 : ℝ) < 4 * 3.84399e8 / (2.3605915e6) ^ 2 * (3.84399e8 / 6.371e6) ^ 2 / (1 + 1 / 81.3) := by norm_num
  have k2 : 4 * 3.84399e8 / (2.3605915e6) ^ 2 * (3.84399e8 / 6.371e6) ^ 2 / (1 + 1 / 81.3) < (0.9924 : ℝ) := by norm_num
  rw [e]
  set k := 4 * 3.84399e8 / (2.3605915e6) ^ 2 * (3.84399e8 / 6.371e6) ^ 2 / (1 + 1 / 81.3 : ℝ) with hk
  constructor
  · show (9.82 - 0.05 : ℝ) ≤ _
    nlinarith
  · show _ ≤ (9.82 + 0.05 : ℝ)
    nlinarith

theorem inverse_cube_excluded : g_surface < moonTest 3 := by
  obtain ⟨_, u⟩ := g_surface_bar
  obtain ⟨a, _⟩ := pi_sq
  have e : moonTest 3 = Real.pi ^ 2 * (4 * 3.84399e8 / (2.3605915e6) ^ 2 * (3.84399e8 / 6.371e6) ^ 3 / (1 + 1 / 81.3)) := by
    unfold moonTest; ring
  have k1 : (50 : ℝ) < 4 * 3.84399e8 / (2.3605915e6) ^ 2 * (3.84399e8 / 6.371e6) ^ 3 / (1 + 1 / 81.3) := by norm_num
  have h1 : (100 : ℝ) < moonTest 3 := by rw [e]; nlinarith
  have h2 : (9.82 + 0.05 : ℝ) < 100 := by norm_num
  exact lt_trans (lt_of_le_of_lt u h2) h1

theorem wagons : (20 * 3 / (20 + 10) : ℚ) = 2 ∧ (20 * 3 ^ 2 / 2 : ℚ) = 90 ∧ (30 * 2 ^ 2 / 2 : ℚ) = 60 := by norm_num

/-- rolling without slipping, I = b m r²: from the time derivative of energy conservation -/
theorem rolling (b m v a g s : ℝ) (hm : m ≠ 0) (hv : v ≠ 0) (hb : 1 + b ≠ 0) (h : (1 + b) * m * v * a = m * g * v * s) :
    a = g * s / (1 + b) := by
  rw [eq_div_iff hb]
  have h2 : m * v * (a * (1 + b) - g * s) = 0 := by linear_combination h
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact absurd h3 (mul_ne_zero hm hv)
  · linarith

theorem terminal_speed : (43.2 : ℝ) ^ 2 < 2 * 80 * 9.81 / (1.2 * 0.7) ∧ 2 * 80 * 9.81 / (1.2 * 0.7) < (43.3 : ℝ) ^ 2 := by
  constructor <;> norm_num

end

end WikiPhysics.Mechanics
