import WikiPhysics.Basic

/-!
# Perfect fluid — זורם מושלם

* `cylinder_normal`, `cylinder_pressure_symmetric`: potential flow round a cylinder: no flow through the surface, and the surface pressure is the same in front and behind.
* `boosted_components`, `trace_invariant`: T^{μν} = (ρ+p)U^μU^ν + pη^{μν} for radiation at v = 0.6, and the invariance of the trace for any v.
* `continuity_solution`: ρ = K a^{−n} solves ρ' = −n ρ/a (n = 3, 4 are the cases of the article).
* `acceleration_sign`: ρ + 3p < 0 iff w < −1/3 for ρ > 0.
* `scalar_radiation`: L = X² gives ρ = 3p.
* `water_ratio`: η/s of water is about 30 ħ/k_B.

**Experimental axiom**: minimum η/s of the quark–gluon plasma, 0.085 (+0.026, −0.025) in units ħ/k_B, 90 % credible interval (Bernhard, arXiv:1804.06469; Nature Physics 15 (2019) 1113).
It is a model-dependent Bayesian estimate, not a direct measurement. `holographic_value_within_error_bar`: 1/(4π) lies inside. `better_than_water`: at least 250 times below water.

**Not checked:** the conjectured lower bound itself, the Friedmann equations, the stability of stars.
-/

namespace WikiPhysics.PerfectFluid

noncomputable section

theorem cylinder_normal (U a s : ℝ) (ha : a ≠ 0) : U * (1 - a ^ 2 / a ^ 2) * s = 0 := by
  rw [div_self (pow_ne_zero 2 ha)]; ring

theorem cylinder_pressure_symmetric (p0 q t : ℝ) :
    p0 + q * (1 - 4 * Real.sin t ^ 2) = p0 + q * (1 - 4 * Real.sin (Real.pi - t) ^ 2) := by
  rw [Real.sin_pi_sub]

theorem venturi : (1 / 2 * 1000 * (6 ^ 2 - 2 ^ 2) : ℚ) = 16000 := by norm_num

theorem boosted_components : ((1 + 1 / 3) * (1 / (1 - 0.6 ^ 2)) - 1 / 3 : ℚ) = 1.75 ∧ ((1 + 1 / 3) * (1 / (1 - 0.6 ^ 2)) * 0.6 : ℚ) = 1.25 ∧
    ((1 + 1 / 3) * (1 / (1 - 0.6 ^ 2)) * 0.6 ^ 2 + 1 / 3 : ℚ) = 13 / 12 := by norm_num

/-- g2 is γ² = 1/(1 − v²) -/
theorem trace_invariant (r p v g2 : ℝ) (h : g2 * (1 - v ^ 2) = 1) :
    -((r + p) * g2 - p) + ((r + p) * g2 * v ^ 2 + p) + p + p = -r + 3 * p := by
  linear_combination -(r + p) * h

theorem continuity_solution (K a : ℝ) (n : ℕ) (ha : a ≠ 0) :
    HasDerivAt (fun x : ℝ => K * (x ^ n)⁻¹) (-(n : ℝ) * (K * (a ^ n)⁻¹) / a) a := by
  have h1 := ((hasDerivAt_pow n a).inv (pow_ne_zero n ha)).const_mul K
  convert h1 using 1
  rcases n with _ | m
  · simp
  · have hm : a ^ m ≠ 0 := pow_ne_zero m ha
    simp only [Nat.add_sub_cancel, pow_succ]
    first | (field_simp; done) | (field_simp; ring1)

theorem acceleration_sign (r w : ℝ) (hr : 0 < r) : r + 3 * (w * r) < 0 ↔ w < -(1 / 3) := by
  constructor
  · intro h
    by_contra h2
    push_neg at h2
    nlinarith
  · intro h
    nlinarith

theorem scalar_radiation (X : ℝ) : 2 * X * (2 * X) - X ^ 2 = 3 * X ^ 2 := by ring

theorem water_ratio : (29 : ℝ) < 8.9e-4 / (3.88e3 * 997) / (1.0546e-34 / 1.380649e-23) ∧
    (8.9e-4 / (3.88e3 * 997) / (1.0546e-34 / 1.380649e-23) : ℝ) < 31 := by constructor <;> norm_num

axiom etaS_QGP : ℝ
/-- units ħ/k_B, 90 % credible interval -/
axiom etaS_QGP_bar : (0.085 - 0.025 : ℝ) ≤ etaS_QGP ∧ etaS_QGP ≤ 0.085 + 0.026

theorem holographic_value_within_error_bar : (0.085 - 0.025 : ℝ) ≤ 1 / (4 * Real.pi) ∧ 1 / (4 * Real.pi) ≤ (0.085 + 0.026 : ℝ) := by
  have h1 := Real.pi_gt_three
  have h2 := Real.pi_lt_four
  have hp : (0 : ℝ) < 4 * Real.pi := by linarith
  constructor
  · rw [le_div_iff₀ hp]; linarith
  · rw [div_le_iff₀ hp]; linarith

theorem better_than_water : 250 * etaS_QGP < 29 := by
  obtain ⟨_, b⟩ := etaS_QGP_bar
  have : etaS_QGP ≤ (0.111 : ℝ) := le_trans b (by norm_num)
  linarith

end

end WikiPhysics.PerfectFluid
