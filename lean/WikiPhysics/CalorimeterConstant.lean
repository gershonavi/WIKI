import WikiPhysics.Basic

/-!
# Calorimeter constant (קבוע קלורימטר)

Experimental axioms (CODATA Key Values for Thermodynamics, 1989, at 298.15 K):
`Δ_f H°(H₂O, l) = −285.830 ± 0.040 kJ/mol` and `Δ_f H°(OH⁻, aq) = −230.015 ± 0.040 kJ/mol`
(with the convention `Δ_f H°(H⁺, aq) = 0`).

Theory: Hess's law gives the enthalpy of neutralization of a strong acid by a strong base,
`ΔH = Δ_f H°(H₂O) − Δ_f H°(OH⁻)`, which therefore lies in `−55.815 ± 0.080 kJ/mol`
(worst-case sum of the two bars; this combined bar is ours).

The calorimetry numbers of the article (electrical calibration, method of mixtures,
neutralization run) are an illustrative worked example, not a published measurement;
they are checked by `norm_num`. The exclusion theorem shows that the same run, analysed
while ignoring the calorimeter constant, gives `−50.79 kJ/mol`, outside the Hess bar.
The energy-balance formula for the calorimeter constant is proved as an identity.
-/

namespace WikiPhysics.CalorimeterConstant

open WikiPhysics

/-! ## Energy balance -/

/-- Method of mixtures: from `m c (T_h − T_f) = (m c + C)(T_f − T_c)` follows
`C = m c (T_h + T_c − 2T_f)/(T_f − T_c)`. -/
theorem mixtures_formula (m c C Th Tc Tf : ℝ) (hT : Tf - Tc ≠ 0)
    (hbal : m * c * (Th - Tf) = (m * c + C) * (Tf - Tc)) :
    C = m * c * (Th + Tc - 2 * Tf) / (Tf - Tc) := by
  rw [eq_div_iff hT]
  linear_combination -hbal

/-! ## Worked example -/

/-- Electrical calibration: `q = V I t = 12 V · 1.5 A · 120 s = 2160 J`, `ΔT = 2.40 K`. -/
theorem electrical : (12:ℝ) * 1.5 * 120 = 2160 ∧ (2160:ℝ) / 2.4 = 900 ∧
    (900:ℝ) - 150 * 4.184 = 272.4 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

/-- Mixtures: 50 g at 60 °C into 50 g at 20 °C, final 38.2 °C: `C ≈ 41.38 J/K`. -/
theorem mixtures_value :
    (41.38:ℝ) < 50 * 4.184 * (60 + 20 - 2 * 38.2) / (38.2 - 20) ∧
    50 * 4.184 * (60 + 20 - 2 * 38.2) / (38.2 - 20) < (41.39:ℝ) := by
  constructor <;> norm_num

/-- Neutralization run: total heat capacity `100 · 4.184 + 41.38 = 459.78 J/K`,
`ΔT = 6.07 K`, `n = 0.0500 mol`: `ΔH = −C_tot ΔT / n` in kJ/mol. -/
noncomputable def dH_run : ℝ := -(100 * 4.184 + 41.38) * 6.07 / 0.0500 / 1000

/-- The same run with the calorimeter constant ignored. -/
noncomputable def dH_naive : ℝ := -(100 * 4.184) * 6.07 / 0.0500 / 1000

/-! ## Hess's law against CODATA -/

axiom fH_water : ℝ
axiom fH_water_bar : (-285.830 - 0.040:ℝ) ≤ fH_water ∧ fH_water ≤ -285.830 + 0.040
axiom fH_OH : ℝ
axiom fH_OH_bar : (-230.015 - 0.040:ℝ) ≤ fH_OH ∧ fH_OH ≤ -230.015 + 0.040

/-- Our combined bar for the neutralization enthalpy (kJ/mol). -/
def neut_bar : Bar := pm (-55.815) 0.080

/-- Hess's law: `H⁺ + OH⁻ → H₂O`. -/
noncomputable def dH_hess : ℝ := fH_water - fH_OH

theorem hess_within_error_bar : neut_bar.mem dH_hess := by
  unfold neut_bar dH_hess
  have a := fH_water_bar
  have b := fH_OH_bar
  simp only [pm]
  constructor <;> linarith [a.1, a.2, b.1, b.2]

theorem run_within_error_bar : neut_bar.mem dH_run := by
  unfold neut_bar dH_run; simp only [pm]; constructor <;> norm_num

theorem naive_outside_error_bar : ¬ neut_bar.mem dH_naive := by
  unfold neut_bar dH_naive
  intro h
  have h2 := h.2
  norm_num at h2

end WikiPhysics.CalorimeterConstant
