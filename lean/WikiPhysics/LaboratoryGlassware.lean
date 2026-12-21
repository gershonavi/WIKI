import WikiPhysics.Basic

/-!
# Laboratory glassware — water density, calibration, thermal shock

* Experimental axiom: the maximum density of air-free Standard Mean Ocean Water at
  101 325 Pa, ρ_max = 999.974 950 ± 0.000 84 kg/m³ (Tanaka et al., Metrologia 38, 301 (2001)),
  the reference value used to calibrate volumetric glassware gravimetrically.
* Within (honest note: a consistency check inside the same formula): Tanaka's formula
  ρ(t) = a₅[1 − (t + a₁)²(t + a₂)/(a₃(t + a₄))], evaluated at 4.00 °C instead of the exact
  maximum (3.983 °C), is still within the bar.
* Excluded: the density at 20 °C (998.2067), the old pre-1964 litre convention (1 kg/dm³
  exactly, 1000), and the Thiesen-era value 999.972 kg/m³.
* Calculations: ρ(20 °C) and ρ(25 °C) from the formula, and the 0.116 % volume change of water
  between them; the air-buoyancy factor of a weighing; volume change of a borosilicate flask;
  thermal-shock temperature differences of soda-lime and borosilicate glass; volume per
  millimetre of a 50 mL burette.
-/

namespace WikiPhysics.LaboratoryGlassware

/-- Tanaka et al. (2001) formula, kg/m³, t in °C. -/
noncomputable def rhoW (t : ℝ) : ℝ :=
  999.974950 * (1 - (t + -3.983035) ^ 2 * (t + 301.797) / (522528.9 * (t + 69.34881)))

axiom rhoMax : ℝ
axiom tanaka_rho_max : (pm 999.974950 0.00084).mem rhoMax

theorem rho_at_4C_within_error_bar : (pm 999.974950 0.00084).mem (rhoW 4) := by
  unfold rhoW pm Bar.mem; constructor <;> norm_num

theorem rho_20_excluded : ¬ (pm 999.974950 0.00084).mem (998.2067 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨h, _⟩; norm_num at h

theorem old_litre_excluded : ¬ (pm 999.974950 0.00084).mem (1000 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨_, h⟩; norm_num at h

theorem thiesen_excluded : ¬ (pm 999.974950 0.00084).mem (999.972 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨h, _⟩; norm_num at h

theorem rho_20C : 998.2067 < rhoW 20 ∧ rhoW 20 < 998.2068 := by
  unfold rhoW; constructor <;> norm_num

theorem rho_25C : 997.0470 < rhoW 25 ∧ rhoW 25 < 997.0471 := by
  unfold rhoW; constructor <;> norm_num

theorem water_expansion_20_25 :
    (0.00116 : ℝ) < 998.2067 / 997.0470 - 1 ∧ (998.2067 : ℝ) / 997.0470 - 1 < 0.00117 := by
  constructor <;> norm_num

/-- Buoyancy factor 1 + ρ_air (1/ρ_w − 1/ρ_weights), g/cm³. -/
theorem buoyancy_factor :
    (1.00105 : ℝ) < 1 + 0.0012 * (1 / 0.9982 - 1 / 8.0) ∧ (1 : ℝ) + 0.0012 * (1 / 0.9982 - 1 / 8.0) < 1.00106 := by
  constructor <;> norm_num

/-- 100 mL borosilicate flask warmed 5 K: 3 α ΔT V (mL). -/
theorem flask_expansion : (3 : ℝ) * 3.3e-6 * 5 * 100 = 0.00495 := by norm_num

/-- ΔT = σ (1 − ν) / (E α), σ = 50 MPa. -/
theorem thermal_shock :
    (189 : ℝ) < 50e6 * (1 - 0.20) / (64e9 * 3.3e-6) ∧ (50e6 : ℝ) * (1 - 0.20) / (64e9 * 3.3e-6) < 190 ∧
      (61 : ℝ) < 50e6 * (1 - 0.22) / (70e9 * 9.0e-6) ∧ (50e6 : ℝ) * (1 - 0.22) / (70e9 * 9.0e-6) < 62 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Burette of 11 mm bore: mL per mm of height, π r² h with π bounds. -/
theorem burette_per_mm :
    (0.094 : ℝ) < Real.pi * (5.5e-3) ^ 2 * 1e-3 * 1e6 ∧ Real.pi * (5.5e-3) ^ 2 * 1e-3 * 1e6 < 0.096 := by
  have p1 := Real.pi_gt_d2
  have p2 := Real.pi_lt_d2
  constructor <;> nlinarith

end WikiPhysics.LaboratoryGlassware
