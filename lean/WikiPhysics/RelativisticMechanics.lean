import WikiPhysics.Basic

/-!
# Relativistic mechanics — worked numbers
-/

namespace WikiPhysics.RelativisticMechanics

/-- Four-velocity at v = 0.6 c: γ = 1.25, U = (1.25 c, 0.75 c), and U·U = c². -/
theorem four_velocity_norm : (1.25 : ℝ) ^ 2 - 0.75 ^ 2 = 1 ∧ 1 / Real.sqrt (1 - 0.6 ^ 2) = (1.25 : ℝ) := by
  refine ⟨by norm_num, ?_⟩
  rw [show (1 : ℝ) - 0.6 ^ 2 = 0.8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num

/-- Energy–momentum relation from E = γ m c², p = γ m v (units c = 1):
E² - p² = m² whenever γ² (1 - v²) = 1. -/
theorem energy_momentum (m v g : ℝ) (hg : g ^ 2 * (1 - v ^ 2) = 1) :
    (g * m) ^ 2 - (g * m * v) ^ 2 = m ^ 2 := by
  have : (g * m) ^ 2 - (g * m * v) ^ 2 = m ^ 2 * (g ^ 2 * (1 - v ^ 2)) := by ring
  rw [this, hg, mul_one]

/-- Electron with K = 1 MeV (mc² = 0.511 MeV): γ = 1 + K/mc² is between 2.956 and 2.957,
and v/c = √(1 - 1/γ²) is between 0.941 and 0.942 — while Newton would give √(2K/m) > 1.97 c. -/
theorem electron_gamma : (2.956 : ℝ) < 1 + 1 / 0.51099895 ∧ 1 + 1 / 0.51099895 < (2.957 : ℝ) := by
  constructor <;> norm_num

theorem electron_speed_sq : (0.885 : ℝ) < 1 - 1 / 2.957 ^ 2 ∧ 1 - 1 / 2.956 ^ 2 < (0.886 : ℝ) := by
  constructor <;> norm_num

theorem newton_superluminal : (1 : ℝ) < Real.sqrt (2 * 1 / 0.51099895) := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num

/-- Kinetic energy at β = 0.1: γ - 1 vs. the Newtonian ½β² = 0.005; the next term 3/8 β⁴ closes the gap. -/
theorem ke_series : (0.005 : ℝ) + 3 / 8 * 0.1 ^ 4 = 0.0050375 := by norm_num

/-- 21 kt of TNT (4.184e12 J/kt) is (0.97, 0.98) g of mass-energy. -/
theorem bomb_gram : (0.97e-3 : ℝ) < 21 * 4.184e12 / 299792458 ^ 2 ∧
    21 * 4.184e12 / 299792458 ^ 2 < (0.98e-3 : ℝ) := by
  constructor <;> norm_num

/-- Burning hydrogen (571.6 kJ per 36 g of water): Δm/m between 1.7e-10 and 1.8e-10. -/
theorem chemistry_fraction : (1.7e-10 : ℝ) < 571.6e3 / 299792458 ^ 2 / 0.036 ∧
    571.6e3 / 299792458 ^ 2 / 0.036 < (1.8e-10 : ℝ) := by
  constructor <;> norm_num

/-- LHC: 6.8 TeV protons on a 2804 m bending radius need B = p/(eR) ≈ 8.09 T. -/
theorem lhc_field : (8.08 : ℝ) < 6.8e12 / (299792458 * 2804) ∧ 6.8e12 / (299792458 * 2804) < (8.10 : ℝ) := by
  constructor <;> norm_num

/-- Deuteron: mass defect (u) times 931.49410242 MeV/u. -/
def massDefect : ℝ := 1.007276466621 + 1.00866491595 - 2.013553212745

theorem mass_defect_value : massDefect = 0.002388169826 := by unfold massDefect; norm_num

/-- Binding energy of the deuteron from γ-ray spectroscopy of n + p → d + γ (Kessler et al. 1999), MeV. -/
axiom B_d : ℝ
axiom B_d_measured : (pm 2.22456614 0.00000041).mem B_d

theorem mc2_within_error_bar : (pm 2.22456614 0.00000041).mem (massDefect * 931.49410242) := by
  unfold massDefect; constructor <;> norm_num

/-- Newtonian mass conservation (no mass defect) is excluded. -/
theorem mass_conservation_excluded : ¬ (pm 2.22456614 0.00000041).mem 0 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

end WikiPhysics.RelativisticMechanics
