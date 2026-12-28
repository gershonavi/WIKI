import WikiPhysics.Basic

/-!
# Inverse Compton scattering (פיזור קומפטון הפוך)

**Experimental axiom** (keV): difference between the J/ψ mass obtained when the beam energy is measured by laser
backscattering and the known mass, `1.2 ± 14.7` (VEPP-4M, quoted in arXiv:1404.2094; published error).
* `recoil_formula_within_error_bar`: the full formula, inverted, returns the true beam energy (`inversion`), so the predicted
  difference is 0: inside;
* `no_recoil_excluded`: the approximation `ω = 4γ²ε`, applied to the same measured `ω`, would shift the mass by more than
  4000 keV.

Derivations: `invariant_relation`, `edge_exact` (head-on), `edge_formula`, `limits`, `power_ratio`.
Numbers: the table of examples, 4.29 MeV, cooling time in the cosmic background.

Not checked: the angular averages themselves (their use in the factor 4/3 is), `E − P ≈ m²/2E`, power-law spectra, the figure.
* `half_at_inverse_gamma`: the angular formula gives half at θ = 1/γ; `collimator`: 1/(1+0.04). `average_power`: γ²(1+β²/3) − 1 = (4/3)γ²β² when γ²(1−β²) = 1.
* `cooling_solution`: 1/γ = 1/γ₀ + bt solves dγ/dt = −bγ²; `age_limit`: γ_max after 10⁸ years. `equal_field`, `coma`, `corona`, `half_energy`: worked numbers (optical depth 0.005 of the Coma cluster is a rounded value from memory).
-/

namespace WikiPhysics.InverseCompton

open WikiPhysics

noncomputable section

axiom dM : ℝ
axiom dM_measured : (pm 1.2 14.7).mem dM

/-- largest photon energy; `K = m²/(4ε)` -/
def edge (E K : ℝ) : ℝ := E ^ 2 / (E + K)

/-- `ω = E²/(E+K)` is equivalent to `E² − ω E − ω K = 0`, whose positive root is the beam energy -/
theorem inversion (E K : ℝ) (hE : 0 < E) (hK : 0 < K) :
    (edge E K + Real.sqrt (edge E K ^ 2 + 4 * edge E K * K)) / 2 = E := by
  have hs : 0 < E + K := by linarith
  have e : edge E K ^ 2 + 4 * edge E K * K = (2 * E - edge E K) ^ 2 := by
    unfold edge
    field_simp
    try ring
  have h : 0 ≤ 2 * E - edge E K := by
    have h1 : edge E K ≤ E := by
      unfold edge
      rw [div_le_iff₀ hs]
      nlinarith
    linarith
  rw [e, Real.sqrt_sq h]
  ring

/-- mass difference in keV predicted by the full formula: twice the error of the beam energy (MeV) -/
theorem recoil_formula_within_error_bar (E K : ℝ) (hE : 0 < E) (hK : 0 < K) :
    (pm 1.2 14.7).mem (2000 * ((edge E K + Real.sqrt (edge E K ^ 2 + 4 * edge E K * K)) / 2 - E)) := by
  rw [inversion E K hE hK, sub_self, mul_zero]
  constructor
  · show (1.2 : ℝ) - 14.7 ≤ 0
    norm_num
  · show (0 : ℝ) ≤ 1.2 + 14.7
    norm_num

/-- without recoil `ω = E²/K`; beam 1548.458 MeV, `K = 557700 MeV` -/
theorem no_recoil_excluded : 2000 * (Real.sqrt (edge 1548.458 557700 * 557700) - 1548.458) < -4000 ∧
    2000 * (Real.sqrt (edge 1548.458 557700 * 557700) - 1548.458) < dM := by
  have h : (1.2 : ℝ) - 14.7 ≤ dM := dM_measured.1
  have h2 : Real.sqrt (edge 1548.458 557700 * 557700) < (1546.4 : ℝ) := by
    refine (Real.sqrt_lt' (by norm_num)).2 ?_
    unfold edge; norm_num
  constructor <;> linarith

theorem edge_number : (4.28 : ℝ) < edge 1548 557700 ∧ edge 1548 557700 < (4.29 : ℝ) := by
  unfold edge; constructor <;> norm_num

/-- `p' = p + k − k'` squared, with `p² = p'² = m²`, `k² = k'² = 0` -/
theorem invariant_relation (m2 pk pk' kk' : ℝ) (h : m2 = m2 + 2 * pk - 2 * pk' - 2 * kk') : pk = pk' + kk' := by linarith

theorem edge_exact (E P eps w : ℝ) (hd : E - P + 2 * eps ≠ 0) (h : eps * (E + P) = w * (E - P) + 2 * eps * w) :
    w = eps * (E + P) / (E - P + 2 * eps) := by
  rw [eq_div_iff hd]; linarith

/-- with `E − P = m²/(2E)` and `E + P = 2E` -/
theorem edge_formula (E m eps : ℝ) (hE : 0 < E) (hm : 0 < m) (he : 0 < eps) :
    eps * (2 * E) / (m ^ 2 / (2 * E) + 2 * eps) = edge E (m ^ 2 / (4 * eps)) := by
  unfold edge
  have h1 : m ^ 2 / (2 * E) + 2 * eps ≠ 0 := by positivity
  have h2 : E + m ^ 2 / (4 * eps) ≠ 0 := by positivity
  rw [div_eq_div_iff h1 h2]
  field_simp
  try ring

/-- the photon never takes more than the beam energy, nor more than `4γ²ε = E²/K` -/
theorem limits (E K : ℝ) (hE : 0 < E) (hK : 0 < K) : edge E K < E ∧ edge E K < E ^ 2 / K := by
  have hs : 0 < E + K := by linarith
  unfold edge
  constructor
  · rw [div_lt_iff₀ hs]; nlinarith
  · exact div_lt_div_of_pos_left (by positivity) hK (by linarith)

theorem power_ratio (s c g b U UB : ℝ) (h : 4 / 3 * s * c * g ^ 2 * b ^ 2 ≠ 0) :
    (4 / 3 * s * c * g ^ 2 * b ^ 2 * U) / (4 / 3 * s * c * g ^ 2 * b ^ 2 * UB) = U / UB :=
  mul_div_mul_left U UB h

/-- `4γ²ε` for 50 MeV and 1 GeV electrons and a 1.55 eV laser photon -/
theorem examples : (59000 : ℝ) < 4 * (50 / 0.510999) ^ 2 * 1.55 ∧ 4 * (50 / 0.510999) ^ 2 * 1.55 < (59500 : ℝ) ∧
    (23.7e6 : ℝ) < 4 * (1000 / 0.510999) ^ 2 * 1.55 ∧ 4 * (1000 / 0.510999) ^ 2 * 1.55 < (23.8e6 : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-- cooling time in years for `γ = 10⁴` in the cosmic background -/
theorem cooling : (2.3e8 : ℝ) < 1e4 * 8.187e-14 / (4 / 3 * 6.652e-29 * 2.998e8 * 1e4 ^ 2 * 4.17e-14) / 3.156e7 ∧
    1e4 * 8.187e-14 / (4 / 3 * 6.652e-29 * 2.998e8 * 1e4 ^ 2 * 4.17e-14) / 3.156e7 < (2.4e8 : ℝ) := by
  constructor <;> norm_num

theorem half_at_inverse_gamma (g e : ℝ) (hg : g ≠ 0) : 4 * g ^ 2 * e / (1 + g ^ 2 * (1 / g) ^ 2) = 4 * g ^ 2 * e / 2 := by
  have h : g ^ 2 * (1 / g) ^ 2 = 1 := by field_simp
  rw [h]; norm_num

theorem collimator : (0.96 : ℝ) < 1 / (1 + 0.2 ^ 2) ∧ (1 : ℝ) / (1 + 0.2 ^ 2) < 0.97 := by constructor <;> norm_num

theorem average_power (g b : ℝ) (h : g ^ 2 * (1 - b ^ 2) = 1) : g ^ 2 * (1 + b ^ 2 / 3) - 1 = 4 / 3 * g ^ 2 * b ^ 2 := by
  linear_combination h

theorem cooling_solution (g0 b t : ℝ) (h : 1 / g0 + b * t ≠ 0) :
    HasDerivAt (fun s => (1 / g0 + b * s)⁻¹) (-b * ((1 / g0 + b * t)⁻¹) ^ 2) t := by
  have h1 : HasDerivAt (fun s => 1 / g0 + b * s) b t := by
    simpa using ((hasDerivAt_id t).const_mul b).const_add (1 / g0)
  convert h1.inv h using 1
  rw [inv_pow]
  exact (div_eq_mul_inv _ _).symm

theorem age_limit : (2.3e4 : ℝ) < 1 / (4 * 6.652e-29 * 4.17e-14 / (3 * 9.109e-31 * 2.998e8) * 3.156e15) ∧
    1 / (4 * 6.652e-29 * 4.17e-14 / (3 * 9.109e-31 * 2.998e8) * 3.156e15) < (2.4e4 : ℝ) := by
  constructor <;> norm_num

theorem equal_field : (3.2e-10 : ℝ) ^ 2 < 2 * 1.2566e-6 * 4.17e-14 ∧ 2 * 1.2566e-6 * 4.17e-14 < (3.3e-10 : ℝ) ^ 2 := by
  constructor <;> norm_num

theorem coma : |(2 * 2.7255e3 * (0.005 * (8.2 / 511)) : ℝ) - 0.44| < 0.01 := by rw [abs_lt]; constructor <;> norm_num

theorem corona : |(1 + 4 * 100 / 511 : ℝ) - 1.78| < 0.01 := by rw [abs_lt]; constructor <;> norm_num

/-- at E = m²/(4ε) the edge is half the beam energy -/
theorem half_energy (E : ℝ) (hE : 0 < E) : edge E E = E / 2 := by
  unfold edge
  have h : E ≠ 0 := hE.ne'
  field_simp
  try norm_num

theorem recoil_scale : |(0.511e6 ^ 2 / (4 * 1.55) / 1e9 : ℝ) - 42| < 0.2 := by rw [abs_lt]; constructor <;> norm_num

end

end WikiPhysics.InverseCompton
