import Mathlib

/-!
# Dilution refrigerator — מקרר דילול

* `dilute_enthalpy`: equal chemical potentials, H_c − T S_c = H_d − T S_d with H_c = 11T², S_c = 22T,
  S_d = 106T, give H_d = 95T².
* `power_100mK`, `power_10mK`: 84 and 0.84 microwatts for 100 µmol/s with T_i = T_m.
* `no_load_ratio`: Q = 0 means T_i² = (95/11) T_m²; the ratio 95/11 lies between 2.93² and 2.94².
* `inlet_needed`: with inlet above 2.94 T_m the net cooling is negative.
* `fermi_heat_capacity`: (π²/2)·8.314/0.4006 lies between 102 and 103.
* `still_concentration`: between 1.0 and 1.1 per cent.
* `exchanger_volume`: 8²·256 = 16384.
* `qubit_temperature`: hν/k_B for 5 GHz lies between 0.239 and 0.241 K.

No experimental axiom: the heat-capacity coefficients 22 and 106 J/(mol K²) are rounded handbook values
used as inputs; the phase diagram and the two-fluid picture are not derived here.
-/

namespace WikiPhysics.DilutionRefrigerator

noncomputable section

open Real

theorem dilute_enthalpy (T Hd : ℝ) (h : 11 * T ^ 2 - T * (22 * T) = Hd - T * (106 * T)) :
    Hd = 95 * T ^ 2 := by linarith

/-- cooling power in watts, molar flow n in mol/s -/
def Q (n Tm Ti : ℝ) : ℝ := n * (95 * Tm ^ 2 - 11 * Ti ^ 2)

theorem equal_temperatures (n T : ℝ) : Q n T T = 84 * n * T ^ 2 := by unfold Q; ring

theorem power_100mK : Q 1e-4 0.1 0.1 = 84e-6 := by unfold Q; norm_num

theorem power_10mK : Q 1e-4 0.01 0.01 = 0.84e-6 := by unfold Q; norm_num

theorem no_load (n Tm Ti : ℝ) (hn : n ≠ 0) (h : Q n Tm Ti = 0) : Ti ^ 2 = 95 / 11 * Tm ^ 2 := by
  unfold Q at h
  rcases mul_eq_zero.mp h with h1 | h1
  · exact absurd h1 hn
  · linarith

theorem no_load_ratio : (2.93 : ℝ) ^ 2 < 95 / 11 ∧ (95 : ℝ) / 11 < 2.94 ^ 2 := by
  constructor <;> norm_num

theorem inlet_needed (n Tm Ti : ℝ) (hn : 0 < n) (hT : 0 < Tm) (h : 2.94 * Tm < Ti) :
    Q n Tm Ti < 0 := by
  unfold Q
  have h1 : (2.94 * Tm) ^ 2 < Ti ^ 2 := by
    apply pow_lt_pow_left₀ h (by positivity) (by norm_num)
  have h2 : (0 : ℝ) < Tm ^ 2 := by positivity
  have h3 : 95 * Tm ^ 2 - 11 * Ti ^ 2 < 0 := by nlinarith
  exact mul_neg_of_pos_of_neg hn h3

theorem fermi_heat_capacity : (102 : ℝ) < π ^ 2 / 2 * 8.314 / 0.4006 ∧
    π ^ 2 / 2 * 8.314 / 0.4006 < (103 : ℝ) := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have h3 : (9.869 : ℝ) < π ^ 2 := by nlinarith
  have h4 : π ^ 2 < (9.870 : ℝ) := by nlinarith
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith

theorem still_concentration : (0.010 : ℝ) < 2200 * 27.6e-6 / (8.314 * 0.7) ∧
    2200 * 27.6e-6 / (8.314 * 0.7) < (0.011 : ℝ) := by constructor <;> norm_num

theorem exchanger_volume : (2 ^ 3) ^ 2 * 2 ^ 8 = 16384 := by norm_num

theorem kapitza_area : (10 : ℝ) ^ 4 = 10000 := by norm_num

theorem qubit_temperature : (0.239 : ℝ) < 6.62607015e-34 * 5e9 / 1.380649e-23 ∧
    6.62607015e-34 * 5e9 / 1.380649e-23 < (0.241 : ℝ) := by constructor <;> norm_num

end

end WikiPhysics.DilutionRefrigerator
