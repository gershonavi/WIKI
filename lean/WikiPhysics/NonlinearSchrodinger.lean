import WikiPhysics.Basic

/-!
# Nonlinear Schrödinger equation (משוואת שרדינגר הלא ליניארית)

Exact statements:
* `sech_first`, `sech_second`, `soliton`: `f = 1/cosh t` satisfies `-f/2 + f''/2 + f³ = 0`;
* `gain`: the growth rate of a modulation, `g² = w²/4 (4a² - w²)`, is at most `a⁴`, reached at `w² = 2a²`;
* `peregrine`: the peak of the Peregrine solution is three times the background;
* `two_solitons`: the beat period of N = 2 is π/2.

Experiment (axiom):
* `P1`: power at which a 7 ps pulse left 700 m of fibre unchanged, 1.2 W (Mollenauer, Stolen, Gordon, PRL 45, 1095, 1980).
  The value is from memory and the bar ±0.3 W is **ours** (the effective area of the fibre is known only roughly).
* `soliton_power_within_error_bar`: `|β₂|/(γ T₀²)` with 2.04e-26 s²/m, 1.3e-3 /(W m) and 3.97 ps lies in the bar.
-/

namespace WikiPhysics.NonlinearSchrodinger

noncomputable section

open Real

theorem sech_first (t : ℝ) : HasDerivAt (fun t => 1 / cosh t) (-sinh t / cosh t ^ 2) t := by
  have h := (hasDerivAt_const t (1 : ℝ)).div (Real.hasDerivAt_cosh t) (Real.cosh_pos t).ne'
  exact h.congr_deriv (by ring)

theorem sech_second (t : ℝ) :
    HasDerivAt (fun t => -sinh t / cosh t ^ 2) (1 / cosh t - 2 / cosh t ^ 3) t := by
  have hc : cosh t ≠ 0 := (Real.cosh_pos t).ne'
  have hs : sinh t ^ 2 = cosh t ^ 2 - 1 := by
    have := Real.cosh_sq t
    linarith
  have h1 : HasDerivAt (fun t => -sinh t) (-cosh t) t := (Real.hasDerivAt_sinh t).neg
  have h2 : HasDerivAt (fun t => cosh t ^ 2) (2 * cosh t * sinh t) t :=
    ((Real.hasDerivAt_cosh t).pow 2).congr_deriv (by norm_num)
  have h := h1.div h2 (pow_ne_zero 2 hc)
  refine h.congr_deriv ?_
  have e : (1 / cosh t - 2 / cosh t ^ 3) * (cosh t ^ 2) ^ 2 = cosh t ^ 3 - 2 * cosh t := by
    first
      | (field_simp; ring)
      | field_simp
  rw [div_eq_iff (pow_ne_zero 2 (pow_ne_zero 2 hc)), e]
  linear_combination 2 * cosh t * hs

/-- the equation of the envelope with `u = f(t) e^{iz/2}` -/
theorem soliton (t : ℝ) :
    -(1 / 2) * (1 / cosh t) + 1 / 2 * (1 / cosh t - 2 / cosh t ^ 3) + (1 / cosh t) ^ 3 = 0 := by
  ring

theorem gain (a w : ℝ) : w ^ 2 / 4 * (4 * a ^ 2 - w ^ 2) = a ^ 4 - (w ^ 2 / 2 - a ^ 2) ^ 2 ∧
    w ^ 2 / 4 * (4 * a ^ 2 - w ^ 2) ≤ a ^ 4 := by
  constructor
  · ring
  · nlinarith [sq_nonneg (w ^ 2 / 2 - a ^ 2)]

theorem peregrine : |(1 : ℝ) - 4 * (1 + 2 * 0) / (1 + 4 * 0 ^ 2 + 4 * 0 ^ 2)| = 3 := by norm_num

theorem two_solitons : 2 * π / (3 ^ 2 / 2 - 1 ^ 2 / 2) = π / 2 := by ring

/-! ## The experiment of 1980 -/

axiom P1 : ℝ
axiom P1_bar : (pm 1.2 0.3).mem P1

def P_theory : ℝ := 2.04e-26 / (1.3e-3 * (3.97e-12) ^ 2)

theorem soliton_power_within_error_bar : (pm 1.2 0.3).mem P_theory := by
  unfold P_theory
  constructor <;> norm_num [pm]

/-- half of the soliton period for this pulse is about 0.61 km, shorter than the 0.7 km of the fibre -/
theorem half_period : (3.14 / 4 * (3.97e-12) ^ 2 / 2.04e-26 : ℝ) < 700 ∧
    (600 : ℝ) < 3.14 / 4 * (3.97e-12) ^ 2 / 2.04e-26 := by norm_num

end

end WikiPhysics.NonlinearSchrodinger
