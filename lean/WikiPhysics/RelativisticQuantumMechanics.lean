import WikiPhysics.Basic

/-!
# Relativistic quantum mechanics — worked numbers
-/

namespace WikiPhysics.RelativisticQuantumMechanics

/-- Pauli matrices σx and σz anticommute and square to one (the algebra the Dirac
factorization needs). -/
def sx : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, 0]
def sz : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 0, -1]

theorem sx_sz_anticommute : sx * sz + sz * sx = 0 := by
  unfold sx sz
  rw [Matrix.mul_fin_two, Matrix.mul_fin_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem sx_sq : sx * sx = 1 := by
  unfold sx
  rw [Matrix.mul_fin_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Scalar shadow of the factorization: if a² = b² = 1 and ab + ba = 0 (here in a commutative
ring this forces nothing, so we check the cross terms cancel symbolically):
(c p a + m b)² = c²p² a² + m² b² + c p m (ab + ba). -/
theorem square_expansion (a b p m : ℝ) :
    (p * a + m * b) ^ 2 = p ^ 2 * a ^ 2 + m ^ 2 * b ^ 2 + p * m * (a * b + b * a) := by ring

/-- Fine structure of hydrogen n = 2 (leading order mc²α⁴/32), in Hz: between 10.94 and 10.95 GHz. -/
theorem fine_structure_n2 :
    (10.94e9 : ℝ) < 510998.95 * (1 / 137.035999084) ^ 4 / 32 / 4.135667696e-15 ∧
    510998.95 * (1 / 137.035999084) ^ 4 / 32 / 4.135667696e-15 < (10.95e9 : ℝ) := by
  constructor <;> norm_num

/-- Zitterbewegung of the electron: amplitude ħ/(2mc) ≈ 1.93e-13 m. -/
theorem zitter_amplitude :
    (1.93e-13 : ℝ) < 1.054571817e-34 / (2 * 9.1093837015e-31 * 299792458) ∧
    1.054571817e-34 / (2 * 9.1093837015e-31 * 299792458) < (1.94e-13 : ℝ) := by
  constructor <;> norm_num

/-- Gold 1s electron: v/c ≈ Zα = 79/137.036 ∈ (0.576, 0.577). -/
theorem gold_speed : (0.576 : ℝ) < 79 / 137.036 ∧ 79 / 137.036 < (0.577 : ℝ) := by
  constructor <;> norm_num

/-- Klein–Gordon density of a plane wave is E/(mc²)·|ψ|²: negative for the negative-energy branch. -/
theorem kg_density_sign (E m : ℝ) (hm : 0 < m) (hE : E < 0) : E / m < 0 := div_neg_of_neg_of_pos hE hm

/-- Kusch & Foley (1948): g/2 of the electron. -/
axiom g_half : ℝ
axiom g_half_measured : (pm 1.00119 0.00005).mem g_half

/-- Schwinger: g/2 = 1 + α/(2π) lies inside the error bar. -/
theorem schwinger_within_error_bar : (pm 1.00119 0.00005).mem (1 + 1 / (2 * Real.pi * 137.036)) := by
  constructor
  · show (1.00119 : ℝ) - 0.00005 ≤ 1 + 1 / (2 * Real.pi * 137.036)
    have hp := Real.pi_lt_d2
    have h1 : 1 / (2 * 3.15 * 137.036) ≤ 1 / (2 * Real.pi * 137.036) :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have h2 : (0.00114 : ℝ) ≤ 1 / (2 * 3.15 * 137.036) := by norm_num
    linarith
  · show 1 + 1 / (2 * Real.pi * 137.036) ≤ (1.00119 : ℝ) + 0.00005
    have hp := Real.pi_gt_three
    have h1 : 1 / (2 * Real.pi * 137.036) ≤ 1 / (2 * 3 * 137.036) :=
      one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    have h2 : (1 : ℝ) / (2 * 3 * 137.036) ≤ 0.00124 := by norm_num
    linarith

/-- Dirac's bare value g/2 = 1 is excluded. -/
theorem dirac_bare_excluded : ¬ (pm 1.00119 0.00005).mem 1 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

end WikiPhysics.RelativisticQuantumMechanics
