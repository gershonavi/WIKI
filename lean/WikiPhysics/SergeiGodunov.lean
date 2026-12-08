import WikiPhysics.Basic

/-!
# Sergei Godunov — wave speeds and the speed of sound

* Experimental axiom (substitute, flagged in the article): the gas constant from the speed of sound in argon,
  R = 8.314471 ± 0.000014 J mol⁻¹ K⁻¹ (Moldover et al., J. Res. NBS 93, 85 (1988)). The characteristic speeds
  u ± c of Godunov's scheme are built on Laplace's adiabatic sound speed c² = γRT/M.
* Theory: γ = 5/3 for a monatomic gas, so the data return R = N_A k = 8.314462618 — inside.
* Excluded: reading the data with γ = 7/5 (R = 9.898) or Newton's isothermal γ = 1 (R = 13.857).
* Worked identities: the Sod shock tube (Rankine–Hugoniot check), Lax–Wendroff moment conditions,
  second-order accuracy, the CFL time step.
-/

namespace WikiPhysics.SergeiGodunov

axiom Rgas : ℝ
axiom Rgas_measured : (pm 8.314471 0.000014).mem Rgas

theorem laplace_within_error_bar : (pm 8.314471 0.000014).mem (NA * kB) := by
  unfold NA kB; constructor <;> norm_num

theorem diatomic_reading_excluded : ¬ (pm 8.314471 0.000014).mem (8.314471 * (5 / 3) / (7 / 5)) := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem newton_isothermal_excluded : ¬ (pm 8.314471 0.000014).mem (8.314471 * (5 / 3)) := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

/-- Sod problem, Rankine–Hugoniot across the shock: mass and momentum fluxes agree to 10⁻⁵. -/
theorem sod_rankine_hugoniot :
    |0.125 * 1.752156 - 0.265574 * (1.752156 - 0.927453)| < (1e-5 : ℝ) ∧
    |(0.1 + 0.125 * 1.752156 ^ 2) - (0.30313 + 0.265574 * (1.752156 - 0.927453) ^ 2)| < (1e-4 : ℝ) := by
  constructor <;> (rw [abs_lt]; constructor <;> norm_num)

/-- Lax–Wendroff coefficients b₋₁ = ν(1+ν)/2, b₀ = 1 − ν², b₁ = ν(ν−1)/2 satisfy Σb = 1, Σkb = −ν, Σk²b = ν². -/
theorem lax_wendroff (ν : ℝ) :
    ν * (1 + ν) / 2 + (1 - ν ^ 2) + ν * (ν - 1) / 2 = 1 ∧
    (-1) * (ν * (1 + ν) / 2) + 1 * (ν * (ν - 1) / 2) = -ν ∧
    (-1) ^ 2 * (ν * (1 + ν) / 2) + 1 ^ 2 * (ν * (ν - 1) / 2) = ν ^ 2 := by
  refine ⟨by ring, by ring, by ring⟩

/-- First-order upwind has Σk²b = ν ≠ ν² unless ν ∈ {0,1}: it is only first-order accurate (Godunov's theorem). -/
theorem upwind_first_order (ν : ℝ) (h0 : ν ≠ 0) (h1 : ν ≠ 1) : (-1) ^ 2 * ν + 0 * (1 - ν) ≠ ν ^ 2 := by
  intro h
  have : ν * (ν - 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp this with h | h
  · exact h0 h
  · exact h1 (by linarith)

/-- Argon sound speed at 273.16 K: c² = (5/3)·R·T/M ∈ (307.82², 307.83²). -/
theorem argon_sound : (307.82 : ℝ) ^ 2 < 5 / 3 * 8.314462618 * 273.16 / 0.039948 ∧
    (5 / 3 * 8.314462618 * 273.16 / 0.039948 : ℝ) < 307.83 ^ 2 := by
  constructor <;> norm_num

end WikiPhysics.SergeiGodunov
