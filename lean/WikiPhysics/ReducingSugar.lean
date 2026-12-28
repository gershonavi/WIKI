import WikiPhysics.Basic

/-!
# Reducing sugar — סוכר מחזר

* `anomer_fraction`: 112.2x + 18.7(1 − x) = 52.7 has the solution x = 4/11.
* `chain_mass`, `dextrose_equivalent`: mass of a chain of n glucose units and DE for n = 2, 10, 1000.
* `copper_balance`: atoms and charge of RCHO + 2Cu²⁺ + 5OH⁻ → RCOO⁻ + Cu₂O + 3H₂O.
* `inversion_mass`, `inversion_rotation`, `titration`, `enzyme`: worked numbers.

**Experimental axiom**: the α fraction of glucose in water by nuclear magnetic resonance, 0.37 ± 0.02 (typical literature value; the bar
is OURS). `polarimetry_within_error_bar`: the fraction 4/11 computed from optical rotation is in the bar.
`equal_mixture_excluded`: 1/2 is not.

**Not checked:** reaction mechanisms, the rotation values themselves (textbook inputs), the schematic time courses in the figure.
-/

namespace WikiPhysics.ReducingSugar

noncomputable section

theorem anomer_fraction (x : ℝ) (h : 112.2 * x + 18.7 * (1 - x) = 52.7) : x = 4 / 11 := by linarith

theorem chain_mass (n : ℝ) : 180.16 * n - 18.02 * (n - 1) = 162.14 * n + 18.02 := by ring

def DE (n : ℝ) : ℝ := 100 * 180.16 / (162.14 * n + 18.02)

theorem dextrose_equivalent : |DE 2 - 52.63| < 0.01 ∧ |DE 10 - 10.99| < 0.01 ∧ |DE 1000 - 0.111| < 0.001 := by
  unfold DE; refine ⟨?_, ?_, ?_⟩ <;> rw [abs_lt] <;> constructor <;> norm_num

/-- O: 1 + 5 = 2 + 1 + 3; H: 1 + 5 = 3·2; charge: 2·2 − 5 = −1; electrons: 2 from C, 1 for each Cu -/
theorem copper_balance : 1 + 5 = 2 + 1 + 3 ∧ 1 + 5 = 3 * 2 ∧ (2 * 2 - 5 : ℤ) = -1 ∧ (3 - 1 : ℤ) = 2 * 1 := by norm_num

theorem inversion_mass : |(342.30 + 18.02) / 342.30 * 100 - (105.3 : ℝ)| < 0.05 := by rw [abs_lt]; constructor <;> norm_num

theorem inversion_rotation : ((52.7 - 92) / 2 : ℝ) = -19.65 := by norm_num

theorem titration : (50 / 25 * 2 : ℚ) = 4 := by norm_num

theorem enzyme : |(1.8 - 0.36) / 180.16 * 1000 / 10 - (0.80 : ℝ)| < 0.001 := by rw [abs_lt]; constructor <;> norm_num

axiom alpha_NMR : ℝ
/-- 0.37 ± 0.02 (our bar) -/
axiom alpha_NMR_bar : (pm 0.37 0.02).mem alpha_NMR

theorem polarimetry_within_error_bar : (pm 0.37 0.02).mem (4 / 11) := by constructor <;> norm_num [pm]

theorem equal_mixture_excluded : alpha_NMR < 1 / 2 := by
  obtain ⟨_, b⟩ := alpha_NMR_bar
  have h : (0.37 + 0.02 : ℝ) < 1 / 2 := by norm_num
  exact lt_of_le_of_lt b h

end

end WikiPhysics.ReducingSugar
