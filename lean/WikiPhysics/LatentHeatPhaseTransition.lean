import WikiPhysics.Basic

/-!
# Latent heat of a phase transition (חום מעבר פאזה)

* **Experimental axiom.** The melting point of pure ice at the standard pressure
  101.325 kPa, `Tm = 273.1525 K` (0.0025 °C). The bar `±0.0005 K` is **our** bar
  (a margin around the tabulated value), not a published uncertainty.
* **Theory.** The Clapeyron equation for the ice–water boundary,
  `dT/dP = T Δv / L_fus`, evaluated at the triple point (273.16 K, 611.657 Pa) with the
  densities of water (999.793 kg/m³) and ice Ih (916.72 kg/m³) and `L_fus = 333.5 kJ/kg`.
  A linear shift from the triple-point pressure to 101.325 kPa predicts the melting point:
  `melting_within_error_bar`. `triple_point_outside_error_bar` proves that ignoring the
  pressure (taking the triple-point temperature) is excluded by the bar.
* **Exact algebra.** `sublimation_sum`: at the triple point the enthalpy jumps add,
  `L_sub = L_fus + L_vap` (enthalpy is a state function). `slope_ratio`: with an ideal
  vapour, the ratio of the sublimation and vaporization slopes at the triple point is
  `L_sub / L_vap`. `ehrenfest_first`: continuity of the entropy along a second-order line
  gives `dP/dT = Δc_p / (T v Δα)`.
* **Arithmetic.** Slope bounds, Trouton entropies of water and benzene, the skate-pressure
  example, and the Rutgers jump for aluminium with a parabolic critical field
  (an approximation, not a measurement).
-/

namespace WikiPhysics.LatentHeatPhaseTransition
open WikiPhysics

noncomputable def Ttp : ℝ := 273.16
noncomputable def Ptp : ℝ := 611.657
noncomputable def Patm : ℝ := 101325
noncomputable def rhoW : ℝ := 999.793
noncomputable def rhoI : ℝ := 916.72
noncomputable def Lfus : ℝ := 333.5e3

/-- Clapeyron slope of the melting line, K/Pa. -/
noncomputable def dTdP : ℝ := Ttp * (1 / rhoW - 1 / rhoI) / Lfus

/-- Predicted melting point at one standard atmosphere, K. -/
noncomputable def Tm_pred : ℝ := Ttp + dTdP * (Patm - Ptp)

axiom Tm_meas : ℝ
/-- Our bar: ±0.0005 K around 273.1525 K. -/
axiom Tm_meas_bar : (pm 273.1525 0.0005).mem Tm_meas

theorem dTdP_bounds : (-7.45e-8 : ℝ) < dTdP ∧ dTdP < -7.40e-8 := by
  unfold dTdP Ttp rhoW rhoI Lfus; constructor <;> norm_num

theorem Tm_pred_bounds : (273.1524 : ℝ) < Tm_pred ∧ Tm_pred < 273.1527 := by
  unfold Tm_pred dTdP Ttp rhoW rhoI Lfus Patm Ptp; constructor <;> norm_num

theorem melting_within_error_bar : |Tm_pred - Tm_meas| ≤ 0.0008 := by
  obtain ⟨h1, h2⟩ := Tm_meas_bar
  obtain ⟨p1, p2⟩ := Tm_pred_bounds
  simp only [pm] at h1 h2
  rw [abs_le]; constructor <;> linarith

theorem triple_point_outside_error_bar : Tm_meas < Ttp - 0.006 := by
  obtain ⟨_, h2⟩ := Tm_meas_bar
  simp only [pm] at h2
  unfold Ttp; linarith

/-- Enthalpy is a state function: the jumps around the triple point add up. -/
theorem sublimation_sum (hs hl hg : ℝ) : hg - hs = (hg - hl) + (hl - hs) := by ring

/-- Water numbers at the triple point (kJ/kg): 333.5 + 2500.9 = 2834.4. -/
theorem sublimation_sum_water : (333.5 : ℝ) + 2500.9 = 2834.4 := by norm_num

/-- With an ideal vapour the two Clausius–Clapeyron slopes at the triple point are in the
ratio of the latent heats. -/
theorem slope_ratio (Ls Lv P R T : ℝ) (hLv : Lv ≠ 0) (hP : P ≠ 0) (hR : R ≠ 0) (hT : T ≠ 0) :
    (Ls * P / (R * T ^ 2)) / (Lv * P / (R * T ^ 2)) = Ls / Lv := by
  field_simp

/-- Ehrenfest: from `Δc_p/T · dT = v Δα · dP` (continuity of entropy) follows the slope. -/
theorem ehrenfest_first (dcp T v da dT dP : ℝ) (hT : T ≠ 0) (hv : v ≠ 0) (ha : da ≠ 0)
    (hdT : dT ≠ 0) (h : dcp / T * dT = v * da * dP) :
    dP / dT = dcp / (T * v * da) := by
  have hden : T * v * da ≠ 0 := mul_ne_zero (mul_ne_zero hT hv) ha
  rw [div_eq_div_iff hdT hden]
  have h3 : dcp / T * dT * T = dcp * dT := by
    first | (field_simp; ring) | field_simp
  rw [← h3, h]
  ring

/-- Trouton: ΔS_vap of water (40.66 kJ/mol at 373.12 K) and benzene (30.72 kJ/mol at 353.2 K). -/
theorem trouton_examples :
    (108 : ℝ) < 40660 / 373.12 ∧ (40660 : ℝ) / 373.12 < 110 ∧
    (86 : ℝ) < 30720 / 353.2 ∧ (30720 : ℝ) / 353.2 < 88 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-- Skater of 70 kg on a 3 mm × 20 cm blade: pressure ≈ 1.1 MPa, melting-point shift
between -0.09 and -0.08 K. -/
theorem skate_example :
    (-0.09 : ℝ) < dTdP * (70 * 9.81 / (0.003 * 0.2)) ∧
    dTdP * (70 * 9.81 / (0.003 * 0.2)) < (-0.08 : ℝ) := by
  unfold dTdP Ttp rhoW rhoI Lfus; constructor <;> norm_num

/-- Rutgers jump for aluminium with a parabolic critical field
(`B_c(0) = 10.5 mT`, `T_c = 1.175 K`): Δc = 4 B₀²/(μ₀ T_c), in J/(m³ K). -/
theorem rutgers_aluminium :
    (298 : ℝ) < 4 * 0.0105 ^ 2 / (1.25663706e-6 * 1.175) ∧
    (4 : ℝ) * 0.0105 ^ 2 / (1.25663706e-6 * 1.175) < 300 := by
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

end WikiPhysics.LatentHeatPhaseTransition
