import WikiPhysics.Basic

/-!
# Hydrogen molecule (מולקולת מימן)

Exact statements:
* `two_state`: a symmetric 2x2 problem with overlap: `(J+K)/(1+s)` solves the secular equation (s = S²);
* `cycle`: `124417.491 + 21379.350 - 109678.772 = 36118.069` cm⁻¹;
* `spring`, `ortho_heat`, `rotor`: worked numbers.

Experiment (axioms with published bars, cm⁻¹):
* `D_ortho` = 35999.582834 ± 0.000011 (Hölsch et al., PRL 122, 103002, 2019);
* `D_para` = 36118.0696 ± 0.0004 (Liu et al., 2009, quoted there).
Theory: 35999.582820 ± 0.000026 (Puchalski et al., PRL 122, 103003, 2019).
* `theory_within_error_bar`: the measured central value lies in the bar of the theory;
* `agree`: experiment and theory differ by less than 2.6e-5 cm⁻¹, below one part in 1.3e9;
* `ortho_para`: the difference D_para - D_ortho agrees with `2B - 4D` to 0.003 cm⁻¹.

The rotational constants, the Heitler-London curve (computed for the figure) and the terms of the cycle are from memory
or from our own calculation; the quantum chemistry itself is not formalised.
-/

namespace WikiPhysics.HydrogenMolecule

noncomputable section

/-- secular equation `(J - E)² = (K - s E)²` of the two exchanged configurations -/
theorem two_state (J K s : ℝ) (h1 : 1 + s ≠ 0) (h2 : 1 - s ≠ 0) :
    (J - (J + K) / (1 + s)) ^ 2 = (K - s * ((J + K) / (1 + s))) ^ 2 ∧
    (J - (J - K) / (1 - s)) ^ 2 = (K - s * ((J - K) / (1 - s))) ^ 2 := by
  constructor
  · have : J - (J + K) / (1 + s) = -(K - s * ((J + K) / (1 + s))) := by field_simp; ring
    rw [this]; ring
  · have : J - (J - K) / (1 - s) = K - s * ((J - K) / (1 - s)) := by field_simp; ring
    rw [this]

theorem cycle : (124417.491 + 21379.350 - 109678.772 : ℝ) = 36118.069 := by norm_num

theorem spring : (574 : ℝ) < 8.37e-28 * (8.29e14) ^ 2 ∧ (8.37e-28 * (8.29e14) ^ 2 : ℝ) < (576 : ℝ) := by norm_num

theorem ortho_heat : (446 : ℝ) < 1417 * 0.75 / 2.016 ∧ (1417 * 0.75 / 2.016 : ℝ) < (528 : ℝ) := by norm_num

theorem rotor : (2 * 59.334 - 4 * 0.0457 : ℝ) = 118.4852 := by norm_num

/-! ## Dissociation energy -/

axiom D_ortho : ℝ
axiom D_ortho_bar : (pm 35999.582834 0.000011).mem D_ortho
axiom D_para : ℝ
axiom D_para_bar : (pm 36118.0696 0.0004).mem D_para

theorem theory_within_error_bar : (pm 35999.582820 0.000026).mem (35999.582834 : ℝ) := by
  constructor <;> norm_num [pm]

theorem agree : |D_ortho - 35999.582820| < (0.000026 : ℝ) ∧ (0.000026 * 1.3e9 : ℝ) < 35999.582820 := by
  have h1 : (35999.582834 - 0.000011 : ℝ) ≤ D_ortho := D_ortho_bar.1
  have h2 : D_ortho ≤ (35999.582834 + 0.000011 : ℝ) := D_ortho_bar.2
  constructor
  · rw [abs_lt]
    constructor <;> linarith
  · norm_num

theorem ortho_para : |(D_para - D_ortho) - (2 * 59.334 - 4 * 0.0457)| < (0.003 : ℝ) := by
  have h1 : (35999.582834 - 0.000011 : ℝ) ≤ D_ortho := D_ortho_bar.1
  have h2 : D_ortho ≤ (35999.582834 + 0.000011 : ℝ) := D_ortho_bar.2
  have h3 : (36118.0696 - 0.0004 : ℝ) ≤ D_para := D_para_bar.1
  have h4 : D_para ≤ (36118.0696 + 0.0004 : ℝ) := D_para_bar.2
  rw [abs_lt]
  constructor <;> linarith

/-- Heitler and London (about 3.16 eV) are far from the measured well depth, 4.75 eV: about two thirds -/
theorem heitler_london : (0.66 : ℝ) < 3.16 / 4.75 ∧ (3.16 / 4.75 : ℝ) < (0.67 : ℝ) := by norm_num

end

end WikiPhysics.HydrogenMolecule
