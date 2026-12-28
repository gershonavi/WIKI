import Mathlib

/-!
# Ampere — אמפר

e is an exact SI constant and therefore a definition.

* `electrons_per_second`: 1/e is between 6.241509·10¹⁸ and 6.241510·10¹⁸.
* `quantum_route`: V = n h f/(2e), R = h/(i e²) give V/R = (n i/2) e f: h cancels.
* `force_law`: B = μ₀I/(2πd), F/ℓ = I·B with μ₀ = 4π·10⁻⁷ gives 2·10⁻⁷·I²/d.
* `old_definition_within_error_bar`: the PUBLISHED ratio μ₀/(4π·10⁻⁷) = 0.99999999987 ± 0.00000000016 (axiom, CODATA 2022) allows 1, the value fixed by the
  old definition; `old_force`: hence the force of the old definition changed by less than 3·10⁻¹⁰ of itself.
* `phone`, `kettle`, `drift`, `pump`, `silver`, `short_circuit`, `body`: worked numbers.
-/

namespace WikiPhysics.AmpereUnitBasics

noncomputable section

def e : ℝ := 1.602176634e-19

theorem electrons_per_second : 6.241509e18 < 1 / e ∧ 1 / e < 6.241510e18 := by unfold e; constructor <;> norm_num

theorem quantum_route (n i h f q : ℝ) (hh : h ≠ 0) (hq : q ≠ 0) (hi : i ≠ 0) : (n * h * f / (2 * q)) / (h / (i * q ^ 2)) = n * i / 2 * (q * f) := by
  first | (field_simp; done) | (field_simp; ring)

theorem force_law (I d : ℝ) (hd : d ≠ 0) : I * (4 * Real.pi * 1e-7 * I / (2 * Real.pi * d)) = 2e-7 * I ^ 2 / d := by
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  first | (norm_num; done) | (ring_nf; done) | (norm_num; ring)

axiom permeabilityRatio : ℝ
axiom permeabilityRatio_bar : |permeabilityRatio - 0.99999999987| ≤ 0.00000000016

theorem old_definition_within_error_bar : |(1 : ℝ) - 0.99999999987| ≤ 0.00000000016 := by
  rw [abs_le]; constructor <;> norm_num

theorem old_force : |permeabilityRatio * 2e-7 - 2e-7| < 2e-7 * 3e-10 := by
  have h := abs_le.mp permeabilityRatio_bar
  rw [abs_lt]; constructor <;> linarith [h.1, h.2]

theorem phone : (3 : ℝ) * 3600 = 10800 ∧ (6.7e22 : ℝ) < 10800 / 1.602176634e-19 ∧ (3 : ℝ) / 0.25 = 12 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

theorem kettle : (8.6 : ℝ) < 2000 / 230 ∧ (2000 : ℝ) / 230 < 8.7 ∧ (16.6 : ℝ) < 2000 / 120 := by refine ⟨by norm_num, by norm_num, by norm_num⟩

theorem drift : (7.3e-5 : ℝ) < 1 / (8.5e28 * 1.602e-19 * 1e-6) ∧ (1 : ℝ) / (8.5e28 * 1.602e-19 * 1e-6) < 7.4e-5 ∧ (0.26 : ℝ) < 7.3e-5 * 3600 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

theorem short_circuit : (2e-7 : ℝ) * 10 ^ 2 / 0.01 = 0.002 ∧ (2e-7 : ℝ) * 10000 ^ 2 / 0.01 = 2000 := by constructor <;> norm_num

theorem pump : (1.6e-10 : ℝ) < 1.602176634e-19 * 1e9 ∧ (7.74e-4 : ℝ) < 10 / 12906.4 ∧ (10 : ℝ) / 12906.4 < 7.75e-4 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- grams of silver per coulomb -/
theorem silver : (1.1179e-3 : ℝ) < 107.8682 / 96485.33 ∧ (107.8682 : ℝ) / 96485.33 < 1.1181e-3 := by constructor <;> norm_num

theorem body : (230 : ℝ) / 2000 = 0.115 := by norm_num

end

end WikiPhysics.AmpereUnitBasics
