import WikiPhysics.Basic

/-!
# Conformal anomaly (אנומליה קונפורמית)

Checks of the derivations and worked numbers in the article.

Exact statements:
* `maxwell_trace`: for an electric field along `x` the energy density equals the sum of the three pressures (zero trace);
  `trace_in_d`: in `d` dimensions the trace of the field tensor is proportional to `4 - d`;
* `breathing`: energy conservation turns the virial identity into `I'' = 4E/m - 4ω²I` (frequency `2ω`);
* `gap_solution`: `κ² = Λ²/(e^{4π/g} - 1)` solves the bound-state condition `(1/4π) log(1 + Λ²/κ²) = 1/g`;
  `running_2d`: the coupling `1/g(t) = 1/g₀ + t/(2π)` satisfies `g' = -g²/(2π)`;
* `zeta_regulated`: `Σ n xⁿ = x/(1-x)²`, the regulated zero-point sum;
* `critical_bosonic`, `critical_super`: `D - 26 = 0`, and `3D/2 - 15 = 0` gives `D = 10`;
* `trace_quarter`: a rest-frame tensor with total trace `M` and energy `M` has `M/4` in its trace part.

Experiment (axioms):
* `aZ` with `aZ_bar`: `α_s(M_Z) = 0.1180 ± 0.0009`; `aTau` with `aTau_bar`: `α_s(m_τ) = 0.314 ± 0.014`. Both are Particle Data
  Group averages quoted **from memory**, with their published bars.
* `fixed_coupling_outside_error_bars`: the two couplings are different, so exact scale invariance is excluded.

Not checked here: the field-theory derivation of the anomaly, the beta function, the ghost central charges `-26` and `11`,
the numbers of the proton mass decomposition.
-/

namespace WikiPhysics.ConformalAnomaly

noncomputable section

open Real

/-! ## Classical trace -/

theorem maxwell_trace (E : ℝ) : E ^ 2 / 2 - (-(E ^ 2 / 2) + E ^ 2 / 2 + E ^ 2 / 2) = 0 := by ring

/-- `T^μ_μ = F^{μα}F_{μα} - (d/4) F²`. -/
theorem trace_in_d (d F2 : ℝ) : F2 - d / 4 * F2 = (4 - d) / 4 * F2 := by ring

theorem breathing (m ω K U I E : ℝ) (hm : m ≠ 0) (hE : E = K + U + m * ω ^ 2 * I / 2) :
    4 * (K + U) / m - 2 * ω ^ 2 * I = 4 * E / m - 4 * ω ^ 2 * I := by
  rw [hE]; field_simp; ring

/-! ## Delta potential in the plane -/

theorem gap_solution (Λ g : ℝ) (hΛ : Λ ≠ 0) (hg : 0 < g) :
    1 / (4 * π) * log (1 + Λ ^ 2 / (Λ ^ 2 / (exp (4 * π / g) - 1))) = 1 / g := by
  have hpi := pi_pos
  have h1 : 1 < exp (4 * π / g) := by
    rw [← exp_zero]; exact exp_lt_exp.mpr (by positivity)
  have h2 : exp (4 * π / g) - 1 ≠ 0 := by linarith
  have h3 : Λ ^ 2 ≠ 0 := pow_ne_zero 2 hΛ
  have e : 1 + Λ ^ 2 / (Λ ^ 2 / (exp (4 * π / g) - 1)) = exp (4 * π / g) := by
    rw [div_div_cancel₀ h3]; ring
  rw [e, log_exp]
  field_simp

theorem running_2d (g₀ t : ℝ) (h : 1 / g₀ + t / (2 * π) ≠ 0) :
    HasDerivAt (fun t => (1 / g₀ + t / (2 * π))⁻¹) (-((1 / g₀ + t / (2 * π))⁻¹) ^ 2 / (2 * π)) t := by
  have h0 : HasDerivAt (fun t : ℝ => 1 / g₀ + t / (2 * π)) (1 / (2 * π)) t := by
    simpa using ((hasDerivAt_id t).div_const (2 * π)).const_add (1 / g₀)
  convert h0.inv h using 1
  rw [inv_pow]
  ring

/-- doubling the cut-off at `g = 1` lowers the coupling to about 0.90. -/
theorem doubled_cutoff : (0.900 : ℝ) < 1 / (1 + log 2 / (2 * π)) ∧ 1 / (1 + log 2 / (2 * π)) < (0.902 : ℝ) := by
  have h1 := pi_gt_d4; have h2 := pi_lt_d4
  have l1 := log_two_gt_d9; have l2 := log_two_lt_d9
  have hp : 0 < 2 * π := by linarith
  have a : (0.1103 : ℝ) < log 2 / (2 * π) := by rw [lt_div_iff₀ hp]; linarith
  have b : log 2 / (2 * π) < (0.1104 : ℝ) := by rw [div_lt_iff₀ hp]; linarith
  generalize log 2 / (2 * π) = s at a b ⊢
  have hs : 0 < 1 + s := by linarith
  constructor
  · rw [lt_div_iff₀ hs]; linarith
  · rw [div_lt_iff₀ hs]; linarith

/-! ## Zero-point energy -/

theorem zeta_regulated (x : ℝ) (h0 : 0 ≤ x) (h1 : x < 1) : ∑' n : ℕ, (n : ℝ) * x ^ n = x / (1 - x) ^ 2 :=
  tsum_coe_mul_geometric_of_norm_lt_one (by rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1)

theorem critical_bosonic (D : ℝ) : D - 26 = 0 ↔ D = 26 := by constructor <;> intro h <;> linarith

theorem critical_super (D : ℝ) : 3 / 2 * D + (-26 + 11) = 0 ↔ D = 10 := by
  constructor <;> intro h <;> linarith

/-! ## Mass from the trace -/

/-- energy density `ρ`, pressure sum `P`: if the integrated pressures vanish, the trace `ρ - P` equals the mass, and the
trace part `(1/4)(ρ - P)` of the energy is `M/4`. -/
theorem trace_quarter (M P : ℝ) (hP : P = 0) : M - P = M ∧ 1 / 4 * (M - P) = M / 4 := by
  subst hP; constructor <;> ring

theorem proton_budget : (0.20 + 0.17 + 0.29 + 0.34 : ℝ) = 1 ∧ (1 / 4 * (1 - 0.17) : ℝ) = 0.2075 := by norm_num

/-! ## Experiment -/

axiom aZ : ℝ
axiom aZ_bar : (pm 0.1180 0.0009).mem aZ
axiom aTau : ℝ
axiom aTau_bar : (pm 0.314 0.014).mem aTau

theorem fixed_coupling_outside_error_bars : 2 * aZ < aTau := by
  have h1 : aZ ≤ (0.1180 + 0.0009 : ℝ) := aZ_bar.2
  have h2 : (0.314 - 0.014 : ℝ) ≤ aTau := aTau_bar.1
  linarith

end

end WikiPhysics.ConformalAnomaly
