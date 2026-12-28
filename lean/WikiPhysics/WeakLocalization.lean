import WikiPhysics.Basic

/-!
# Weak localization (לוקליזציה חלשה)

Exact statements:
* `two_paths`: `|1 + e^{iφ}|² = 2(1 + cos φ)`; `loop_doubles`: 4 for `φ = 0`, twice the classical 2;
* `log_growth`: `c ln t` has derivative `c/t` (the two-dimensional return integral);
* `flux_period`: the phase `4π e Φ/h` grows by `2π` when `Φ` grows by `h/(2e)`.

Constants (exact SI): `prefactor`: `e²/(πh)` is 1.233e-5 S; `half_flux_quantum`: `h/2e` = 2.068e-15 Wb.

Experiment (one axiom):
* `cone` with `cone_bar`: enhancement factor of coherent backscattering of light in the weak-scattering regime,
  2.00 ± 0.01 (Wiersma et al., PRL 74, 4193, 1995).
* `interference_within_error_bar`: the value 2 is inside; `incoherent_outside_error_bar`: the value 1 is excluded.

Not proved: the prefactor of the conductivity correction, the Hikami–Larkin–Nagaoka formula, the factor -1/2.
-/

namespace WikiPhysics.WeakLocalization

noncomputable section

open Real

theorem two_paths (φ : ℝ) : (1 + cos φ) ^ 2 + (sin φ) ^ 2 = 2 * (1 + cos φ) := by
  have := Real.sin_sq_add_cos_sq φ
  linear_combination this

/-- quantum probability of a loop over the classical sum, both for unit amplitudes -/
def enhancement : ℝ := ((1 + cos 0) ^ 2 + (sin 0) ^ 2) / 2

theorem loop_doubles : enhancement = 2 := by
  unfold enhancement
  rw [cos_zero, sin_zero]; norm_num

axiom cone : ℝ
axiom cone_bar : (pm 2.00 0.01).mem cone

theorem interference_within_error_bar : (pm 2.00 0.01).mem enhancement := by
  rw [loop_doubles]
  constructor
  · show (2.00 - 0.01 : ℝ) ≤ 2; norm_num
  · show (2 : ℝ) ≤ 2.00 + 0.01; norm_num

theorem incoherent_outside_error_bar : 1 < cone := by
  have h : (2.00 - 0.01 : ℝ) ≤ cone := cone_bar.1
  linarith [show (1 : ℝ) < 2.00 - 0.01 by norm_num]

theorem log_growth (c t : ℝ) (ht : t ≠ 0) : HasDerivAt (fun t => c * log t) (c / t) t := by
  convert (Real.hasDerivAt_log ht).const_mul c using 1

/-- `e²/(π h)` in siemens -/
theorem prefactor : (1.232e-5 : ℝ) < e ^ 2 / (π * h) ∧ e ^ 2 / (π * h) < (1.234e-5 : ℝ) := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hp : (0 : ℝ) < π * h := by
    have : (0 : ℝ) < h := by unfold h; norm_num
    positivity
  constructor
  · rw [lt_div_iff₀ hp]; unfold e h; nlinarith
  · rw [div_lt_iff₀ hp]; unfold e h; nlinarith

/-- film of 100 ohm per square, `τ_φ/τ = 10⁴`, `ln 10⁴ = 9.21` -/
theorem film : (0.011 : ℝ) < 1.233e-5 * 9.21 / 0.01 ∧ (1.233e-5 * 9.21 / 0.01 : ℝ) < (0.0115 : ℝ) := by norm_num

theorem half_flux_quantum : (2.067e-15 : ℝ) < h / (2 * e) ∧ h / (2 * e) < (2.069e-15 : ℝ) := by
  unfold h e
  constructor <;> norm_num

theorem flux_period (Φ q p : ℝ) (hq : q ≠ 0) (hp : p ≠ 0) :
    4 * π * q * (Φ + p / (2 * q)) / p = 4 * π * q * Φ / p + 2 * π := by
  field_simp
  ring

end

end WikiPhysics.WeakLocalization
