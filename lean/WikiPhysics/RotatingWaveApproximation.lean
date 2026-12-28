import WikiPhysics.Basic

/-!
# Rotating-wave approximation (קירוב הגל המסתובב)

Checks of the derivations and worked numbers in the article.

Exact statements:
* `two_terms`: `cos ωt · cos ω₀t = ½[cos (ω-ω₀)t + cos (ω+ω₀)t]`, the slow and the fast term;
* `fast_integral`, `fast_bound`: the integral of `cos 2ωt` is `sin 2ωt/(2ω)`, never larger than `1/(2ω)`;
* `resonant_solution`: `(cos Ωt/2, sin Ωt/2)` solves the resonant equations;
* `effective_field`: the detuned Hamiltonian squares to `(Ω²+Δ²)/4`;
* `jaynes_cummings_block`: energies `±g√(n+1)` of the 2×2 block;
* `trap_ratio`: the ratio of the counter-rotating to the co-rotating light shift is `(λ-λ₀)/(λ+λ₀)`.

Experiment (one axiom):
* `shift` with `shift_bar`: Bloch–Siegert shift of a flux qubit coupled to a resonator, about 50 MHz (arXiv:1005.1559).
  The paper gives no uncertainty; the bar `±10 MHz` is **ours**.
* `perturbation_within_error_bar`: `g²/(ω_q+ω_r)` with the measured `g`, `ω_q`, `ω_r` is inside;
  `rwa_outside_error_bar`: the approximation itself predicts zero and is excluded.

Not checked here: the operator bound on the total error (derived in the article), the numerical curves of the figure.
-/

namespace WikiPhysics.RotatingWaveApproximation

noncomputable section

open Real

theorem two_terms (ω ω₀ t : ℝ) :
    cos (ω * t) * cos (ω₀ * t) = 1 / 2 * (cos ((ω - ω₀) * t) + cos ((ω + ω₀) * t)) := by
  rw [sub_mul, add_mul, cos_sub, cos_add]; ring

theorem fast_integral (ω t : ℝ) (h : ω ≠ 0) :
    HasDerivAt (fun t => sin (2 * ω * t) / (2 * ω)) (cos (2 * ω * t)) t := by
  have h0 : HasDerivAt (fun t : ℝ => 2 * ω * t) (2 * ω) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * ω)
  convert h0.sin.div_const (2 * ω) using 1
  field_simp

theorem fast_bound (ω t : ℝ) (h : 0 < ω) : |sin (2 * ω * t) / (2 * ω)| ≤ 1 / (2 * ω) := by
  rw [abs_div, abs_of_pos (by linarith : 0 < 2 * ω)]
  exact div_le_div_of_nonneg_right (abs_sin_le_one _) (by linarith)

theorem resonant_solution (Ω t : ℝ) :
    HasDerivAt (fun t => cos (Ω / 2 * t)) (-(Ω / 2) * sin (Ω / 2 * t)) t ∧
    HasDerivAt (fun t => sin (Ω / 2 * t)) (Ω / 2 * cos (Ω / 2 * t)) t := by
  have h0 : HasDerivAt (fun t : ℝ => Ω / 2 * t) (Ω / 2) t := by
    simpa using (hasDerivAt_id t).const_mul (Ω / 2)
  constructor
  · convert h0.cos using 1; ring
  · convert h0.sin using 1; ring

/-- `(Δ/2)σ_z + (Ω/2)σ_x` applied twice. -/
theorem effective_field (Δ Ω a b : ℝ) :
    Δ / 2 * (Δ / 2 * a + Ω / 2 * b) + Ω / 2 * (Ω / 2 * a - Δ / 2 * b) = (Ω ^ 2 + Δ ^ 2) / 4 * a ∧
    Ω / 2 * (Δ / 2 * a + Ω / 2 * b) - Δ / 2 * (Ω / 2 * a - Δ / 2 * b) = (Ω ^ 2 + Δ ^ 2) / 4 * b := by
  constructor <;> ring

theorem jaynes_cummings_block (g : ℝ) (n : ℕ) :
    (g * sqrt (n + 1)) ^ 2 = g ^ 2 * (n + 1) := by
  rw [mul_pow, sq_sqrt (by positivity)]

/-- light shifts go as `1/(ω₀-ω)` and `1/(ω₀+ω)`, with `ω ∝ 1/λ`. -/
theorem trap_ratio (l l₀ : ℝ) (h : 0 < l₀) (h1 : l₀ < l) :
    (1 / l₀ - 1 / l) / (1 / l₀ + 1 / l) = (l - l₀) / (l + l₀) := by
  have h2 : 0 < l := by linarith
  have e1 : 1 / l₀ - 1 / l = (l - l₀) / (l₀ * l) := by field_simp
  have e2 : 1 / l₀ + 1 / l = (l + l₀) / (l₀ * l) := by field_simp
  have h3 : l₀ * l ≠ 0 := by positivity
  rw [e1, e2, div_div_div_cancel_right₀ h3]

theorem trap_numbers : (0.154 : ℝ) < (1064 - 780) / (1064 + 780) ∧ ((1064 - 780) / (1064 + 780) : ℝ) < (0.1541 : ℝ) ∧
    (0.862 : ℝ) < (10600 - 780) / (10600 + 780) ∧ ((10600 - 780) / (10600 + 780) : ℝ) < (0.863 : ℝ) := by norm_num

/-- 50 MHz Rabi frequency at 5 GHz: shift `Ω²/(4ω)` = 0.125 MHz. -/
theorem qubit_shift : (50 ^ 2 / (4 * 5000) : ℝ) = 0.125 := by norm_num

/-- the error bound of the article for a π pulse: `(1 + 3π/2)/2 < 2.86`. -/
theorem pulse_bound : (1 + 3 * π / 2) / 2 < (2.86 : ℝ) := by
  have := pi_lt_d4; linarith

/-! ## Experiment (MHz) -/

axiom shift : ℝ
axiom shift_bar : (pm 50 10).mem shift

theorem perturbation_within_error_bar : (pm 50 10).mem (820 ^ 2 / (4200 + 8130)) := by
  constructor
  · show (50 - 10 : ℝ) ≤ _; norm_num
  · show _ ≤ (50 + 10 : ℝ); norm_num

theorem rwa_outside_error_bar : 0 < shift := by
  have h : (50 - 10 : ℝ) ≤ shift := shift_bar.1
  linarith

/-- virtual excitation of the ground state, `(g/(ω_q+ω_r))²`, is 0.44%. -/
theorem vacuum_dressing : (0.0044 : ℝ) < (820 / (4200 + 8130)) ^ 2 ∧
    ((820 / (4200 + 8130)) ^ 2 : ℝ) < (0.0045 : ℝ) := by norm_num

end

end WikiPhysics.RotatingWaveApproximation
