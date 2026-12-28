import WikiPhysics.Basic

/-!
# BaBar experiment

Kinematics (exact): `invariant_mass`: `(E₁+E₂)² - (E₁-E₂)² = 4E₁E₂`; `beams`: 9.0 and 3.1 GeV give 10.56 GeV and
`βγ = 0.56`, so a B meson flies about a quarter of a millimetre in one lifetime.

Experiment (axioms). For each published value `x ± stat ± syst` the bar used here is the **linear sum** of the two
errors (our conservative choice).
* `sin2b`: 0.687 ± 0.028 ± 0.012 (PRD 79, 072009, 2009): `no_cp_violation_outside_error_bar`.
* `rDstar`: 0.332 ± 0.024 ± 0.018 (PRL 109, 101802, 2012), against the Standard Model value 0.252 ± 0.003 quoted there:
  `standard_model_outside_error_bar`. Outside this bar is **not** a discovery: the published significance of this ratio
  alone is 2.7σ.
* `dST`: -1.37 ± 0.14 ± 0.06 (PRL 109, 211801, 2012): `time_symmetry_outside_error_bar`.

Also `runs`: the table of integrated luminosities adds up to 513.71 per femtobarn.
-/

namespace WikiPhysics.BaBarExperiment

noncomputable section

theorem invariant_mass (E₁ E₂ : ℝ) : (E₁ + E₂) ^ 2 - (E₁ - E₂) ^ 2 = 4 * (E₁ * E₂) := by ring

/-- centre-of-mass energy in GeV for massless beams -/
def W : ℝ := √(4 * (9.0 * 3.1))

theorem W_bounds : (10.56 : ℝ) < W ∧ W < (10.57 : ℝ) := by
  unfold W
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem boost : (0.558 : ℝ) < (9.0 - 3.1) / W ∧ (9.0 - 3.1) / W < (0.559 : ℝ) := by
  obtain ⟨h1, h2⟩ := W_bounds
  have hp : (0 : ℝ) < W := by linarith [show (0 : ℝ) < 10.56 by norm_num]
  constructor
  · rw [lt_div_iff₀ hp]; linarith [show (0.558 : ℝ) * 10.57 < 9.0 - 3.1 by norm_num]
  · rw [div_lt_iff₀ hp]; linarith [show (9.0 - 3.1 : ℝ) < 0.559 * 10.56 by norm_num]

/-- micrometres, lifetime 1.519 ps -/
theorem flight : (253 : ℝ) < 0.558 * (299792458 * 1.519e-12 * 1e6) ∧
    (0.559 * (299792458 * 1.519e-12 * 1e6) : ℝ) < (255 : ℝ) := by norm_num

axiom sin2b : ℝ
axiom sin2b_bar : (pm 0.687 0.040).mem sin2b

theorem no_cp_violation_outside_error_bar : 0 < sin2b := by
  have h : (0.687 - 0.040 : ℝ) ≤ sin2b := sin2b_bar.1
  linarith [show (0 : ℝ) < 0.687 - 0.040 by norm_num]

axiom rDstar : ℝ
axiom rDstar_bar : (pm 0.332 0.042).mem rDstar

theorem standard_model_outside_error_bar : (0.252 + 0.003 : ℝ) < rDstar := by
  have h : (0.332 - 0.042 : ℝ) ≤ rDstar := rDstar_bar.1
  linarith [show (0.252 + 0.003 : ℝ) < 0.332 - 0.042 by norm_num]

axiom dST : ℝ
axiom dST_bar : (pm (-1.37) 0.20).mem dST

theorem time_symmetry_outside_error_bar : dST < 0 := by
  have h : dST ≤ (-1.37 + 0.20 : ℝ) := dST_bar.2
  linarith [show (-1.37 + 0.20 : ℝ) < 0 by norm_num]

theorem runs : (22.93 + 68.19 + 34.72 + 109.60 + 146.61 + 86.06 + 45.60 : ℝ) = 513.71 := by norm_num

/-- out of 100 decays at the maximum of the oscillation -/
theorem maximal_asymmetry : (84 : ℝ) < 100 * (1 + 0.687) / 2 ∧ (100 * (1 + 0.687) / 2 : ℝ) < (85 : ℝ) := by norm_num

end

end WikiPhysics.BaBarExperiment
