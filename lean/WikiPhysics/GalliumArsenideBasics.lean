import WikiPhysics.Basic

/-!
# Gallium arsenide — גליום ארסניד

* `density_within_error_bar`: 4 M / (N_A a³) with a = 5.65325 Å and M = 144.645 g/mol.
* `varshni_within_error_bar`: 1.519 − 5.405e-4 T²/(T + 204) at 300 K; `varshni_77`.
* `wavelength`: hc/(1.424 eV) between 870 and 871 nm.
* `efficiency_within_error_bar`: V J FF / P of the record cell.
* `hall_universality_within_error_bar`: a zero difference between GaAs and graphene.
* `collision_time`, `donor_energy`, `donor_radius`, `intrinsic_resistivity`, `alas_mismatch`, `gunn_frequency`.

**Experimental axioms.** Efficiency 29.1 ± 0.6 % (solar cell efficiency tables) and the relative difference of the quantised Hall resistances
(−4.7 ± 8.6)·10⁻¹¹ (Janssen et al. 2011) carry their published bars. The density 5.3176 ± 0.001 g/cm³ and the gap 1.424 ± 0.005 eV
have **bars of our own**: no published uncertainty was found.

**Not checked:** the exponential in n_i, the valley populations and the empirical velocity–field curves.
-/

namespace WikiPhysics.GalliumArsenideBasics

noncomputable section

axiom rho : ℝ
axiom rho_bar : (pm 5.3176 0.001).mem rho
axiom gap : ℝ
axiom gap_bar : (pm 1.424 0.005).mem gap
axiom eta : ℝ
axiom eta_bar : (pm 29.1 0.6).mem eta
/-- relative difference of the Hall resistances in units of 10⁻¹¹ -/
axiom dHall : ℝ
axiom dHall_bar : (pm (-4.7) 8.6).mem dHall

/-- a in units of 10⁻⁸ cm, so a³ N_A is in units of 10⁻²⁴ · 10²³ -/
def density : ℝ := 4 * 144.645 / (6.02214076 / 10 * 5.65325 ^ 3)

theorem density_value : (5.3175 : ℝ) < density ∧ density < (5.3177 : ℝ) := by
  unfold density; constructor <;> norm_num

theorem density_within_error_bar : (pm 5.3176 0.001).mem density := by
  obtain ⟨a, b⟩ := density_value
  constructor
  · show (5.3176 : ℝ) - 0.001 ≤ _; linarith
  · show _ ≤ (5.3176 : ℝ) + 0.001; linarith

theorem density_error : |density - rho| < 0.0012 := by
  obtain ⟨a, b⟩ := density_value
  obtain ⟨c1, c2⟩ := rho_bar
  dsimp only [pm] at c1 c2
  rw [abs_lt]; constructor <;> linarith

def varshni (T : ℝ) : ℝ := 1.519 - 5.405e-4 * T ^ 2 / (T + 204)

theorem varshni_300 : (1.4224 : ℝ) < varshni 300 ∧ varshni 300 < (1.4226 : ℝ) := by
  unfold varshni; constructor <;> norm_num

theorem varshni_77 : (1.507 : ℝ) < varshni 77 ∧ varshni 77 < (1.508 : ℝ) := by
  unfold varshni; constructor <;> norm_num

theorem varshni_within_error_bar : (pm 1.424 0.005).mem (varshni 300) := by
  obtain ⟨a, b⟩ := varshni_300
  constructor
  · show (1.424 : ℝ) - 0.005 ≤ _; linarith
  · show _ ≤ (1.424 : ℝ) + 0.005; linarith

/-- metres -/
theorem wavelength : (870e-9 : ℝ) < WikiPhysics.h * c / (1.424 * WikiPhysics.e) ∧ WikiPhysics.h * c / (1.424 * WikiPhysics.e) < (871e-9 : ℝ) := by
  unfold WikiPhysics.h c WikiPhysics.e; constructor <;> norm_num

theorem efficiency_within_error_bar : (pm 29.1 0.6).mem (1.1272 * 29.78 * 0.867) := by
  constructor
  · show (29.1 : ℝ) - 0.6 ≤ _; norm_num
  · show _ ≤ (29.1 : ℝ) + 0.6; norm_num

theorem hall_universality_within_error_bar : (pm (-4.7) 8.6).mem 0 := by
  constructor
  · show (-4.7 : ℝ) - 8.6 ≤ _; norm_num
  · show _ ≤ (-4.7 : ℝ) + 8.6; norm_num

theorem collision_time : (3.2e-13 : ℝ) < 0.85 * 0.067 * 9.109e-31 / 1.602e-19 ∧ (0.85 : ℝ) * 0.067 * 9.109e-31 / 1.602e-19 < 3.3e-13 := by
  constructor <;> norm_num

theorem donor_energy : (0.0054 : ℝ) < 13.6 * 0.067 / 12.9 ^ 2 ∧ (13.6 : ℝ) * 0.067 / 12.9 ^ 2 < 0.0055 := by
  constructor <;> norm_num

theorem donor_radius : (10.1 : ℝ) < 0.0529 * 12.9 / 0.067 ∧ (0.0529 : ℝ) * 12.9 / 0.067 < 10.2 := by
  constructor <;> norm_num

theorem intrinsic_resistivity : (3.3e8 : ℝ) < 1 / (1.602e-19 * 2.1e6 * 8900) ∧ (1 : ℝ) / (1.602e-19 * 2.1e6 * 8900) < 3.4e8 := by
  constructor <;> norm_num

theorem alas_mismatch : (0.0012 : ℝ) < (5.6605 - 5.65325) / 5.65325 ∧ ((5.6605 : ℝ) - 5.65325) / 5.65325 < 0.0013 := by
  constructor <;> norm_num

/-- v / L with v = 10⁷ cm/s and L = 10⁻³ cm -/
theorem gunn_frequency : (1e7 : ℝ) / 1e-3 = 1e10 := by norm_num

theorem mobility_ratio : (4.4e7 : ℝ) / 8500 > 5000 := by norm_num

end

end WikiPhysics.GalliumArsenideBasics
