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

Not checked: the factor 4/3 (angular average), `E − P ≈ m²/2E`, power-law spectra, the figure.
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

end

end WikiPhysics.InverseCompton
