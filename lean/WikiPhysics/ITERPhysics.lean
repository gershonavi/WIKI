import Mathlib

/-!
# ITER — פרויקט איטר

* `self_heating`: with one fifth of the fusion power staying in the plasma, (Q/5)/(Q/5 + 1) = Q/(Q + 5); values at Q = 1 and 10.
* `fusion_energy_within_error_bar`: (2.014102 + 3.016049 − 4.002602 − 1.008665)·931.494 MeV agrees with the measured reaction energy
  (axiom: 17.589 ± 0.010 MeV, OUR bar) within 0.02 MeV.
* `stored_energy`, `confinement`: W = 3nTV is 357–359 MJ and W/150 MW is between 2.3 and 2.5 s.
* `ampere_turns`: B·2πR/μ₀ = 1.643·10⁸ A. `coil_field`: 5.3·6.2/11.8 = 2.78 m.
* `jet_ratio`, `density_limit`, `reactions`, `tritium`, `gyroradius`: the remaining numbers. Machine data are rounded design values, not results.
-/

namespace WikiPhysics.ITERPhysics

noncomputable section

theorem self_heating (Q : ℝ) (hQ : 0 < Q) : (Q / 5) / (Q / 5 + 1) = Q / (Q + 5) := by
  have h1 : Q / 5 + 1 ≠ 0 := by positivity
  have h2 : Q + 5 ≠ 0 := by positivity
  rw [div_eq_div_iff h1 h2]; ring

theorem self_heating_values : (1 : ℝ) / (1 + 5) = 1 / 6 ∧ (10 : ℝ) / (10 + 5) = 2 / 3 := by constructor <;> norm_num

axiom reactionEnergy : ℝ
axiom reactionEnergy_bar : |reactionEnergy - 17.589| ≤ 0.010

theorem fusion_energy_within_error_bar :
    |(2.014102 + 3.016049 - 4.002602 - 1.008665) * 931.494 - reactionEnergy| ≤ 0.02 := by
  have h := abs_le.mp reactionEnergy_bar
  rw [abs_le]; constructor <;> linarith [h.1, h.2]

def stored : ℝ := 3 * 1e20 * (8.9e3 * 1.602177e-19) * 837

theorem stored_energy : 357e6 < stored ∧ stored < 359e6 := by unfold stored; constructor <;> norm_num

theorem confinement : 2.3 < stored / 150e6 ∧ stored / 150e6 < 2.5 := by unfold stored; constructor <;> norm_num

theorem ampere_turns : 5.3 * (2 * Real.pi * 6.2) / (4 * Real.pi * 1e-7) = 164300000 := by
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [div_eq_iff (by positivity)]
  ring

theorem density_limit : (1.19 : ℝ) < 15 / (Real.pi * 2 ^ 2) ∧ 15 / (Real.pi * 2 ^ 2) < (1.20 : ℝ) := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  constructor
  · rw [lt_div_iff₀ (by positivity)]; linarith
  · rw [div_lt_iff₀ (by positivity)]; linarith

theorem coil_field : (2.78 : ℝ) < 5.3 * 6.2 / 11.8 ∧ (5.3 : ℝ) * 6.2 / 11.8 < 2.79 := by constructor <;> norm_num

theorem jet_ratio : (51 : ℝ) < (5.3 / 3.5) ^ 4 * (840 / 85) ∧ ((5.3 : ℝ) / 3.5) ^ 4 * (840 / 85) < 53 := by
  constructor <;> norm_num

theorem reactions : (1.77e20 : ℝ) < 5e8 / (17.59 * 1.602177e-13) ∧ (5e8 : ℝ) / (17.59 * 1.602177e-13) < 1.78e20 := by
  constructor <;> norm_num

theorem tritium : (28 : ℝ) < 1.774e20 * (3.016 * 1.66054e-27) * 3.156e7 ∧
    (1.774e20 : ℝ) * (3.016 * 1.66054e-27) * 3.156e7 < 28.1 := by constructor <;> norm_num

/-- (mv/(eB))² for a 10 keV deuteron at 5.3 T -/
theorem gyroradius : (3.8e-3 : ℝ) ^ 2 < 2 * 3.3436e-27 * (1e4 * 1.602177e-19) / (1.602177e-19 * 5.3) ^ 2 ∧
    (2 : ℝ) * 3.3436e-27 * (1e4 * 1.602177e-19) / (1.602177e-19 * 5.3) ^ 2 < 3.9e-3 ^ 2 := by constructor <;> norm_num

end

end WikiPhysics.ITERPhysics
