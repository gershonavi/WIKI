import WikiPhysics.Basic

/-!
# Fourcault process — drawing a ribbon, and why float glass is 6–7 mm thick

* Experimental axiom: the surface tension of liquid tin at 804 °C, 528.5 ± 1.9 mN/m
  (Schwaneke & Falke, U.S. Bureau of Mines RI 7372, 1970; the bar is the standard error of
  their linear fit — the replicate scatter at this temperature, ±0.1, is smaller).
* Within: their fit γ = 566.84 − 0.0476 t (°C) at t = 804 gives 528.57 (consistency: the
  fit is made from these data).
* Excluded: the constrained-drop law 579 − 0.066 T (K) of a later study, extrapolated to
  1077 K (507.9 mN/m) — a reminder that tin's surface tension depends strongly on the
  oxygen potential; and a typical soda-lime melt (≈ 300 mN/m).
* Calculations: radiative cooling of a 2 mm ribbon from both faces at 1000 K
  (20.4 K/s); throughput of a 2 m × 2 mm ribbon drawn at 1.5 m/min (15 kg/min, 21.6 t/day);
  the hydrostatic pressure of 2 cm of melt (470.9 Pa); the equilibrium thickness of float
  glass h = √(2Sρ_t/(gρ_g(ρ_t−ρ_g))) for S = 0.331 N/m (6.7–6.8 mm).
-/

namespace WikiPhysics.FourcaultProcess

axiom gammaSn804 : ℝ
axiom bureau_of_mines_1970 : (pm 528.5 1.9).mem gammaSn804

theorem linear_fit_within_error_bar : (pm 528.5 1.9).mem (566.84 - 0.0476 * 804) := by
  constructor <;> norm_num

theorem constrained_drop_law_excluded : ¬ (pm 528.5 1.9).mem (579 - 0.066 * (804 + 273.15)) := by
  rintro ⟨h, _⟩; norm_num at h

theorem glass_melt_excluded : ¬ (pm 528.5 1.9).mem (300 : ℝ) := by
  rintro ⟨h, _⟩; norm_num at h

/-- K/s: 2 ε σ T⁴ / (ρ c t). -/
theorem ribbon_cooling_rate :
    (20.4 : ℝ) < 2 * 0.9 * 5.67e-8 * 1000 ^ 4 / (2500 * 1000 * 0.002) ∧
      (2 : ℝ) * 0.9 * 5.67e-8 * 1000 ^ 4 / (2500 * 1000 * 0.002) < 20.5 := by
  constructor <;> norm_num

theorem throughput_kg_per_min : (2 : ℝ) * 0.002 * 1.5 * 2500 = 15 := by norm_num

theorem throughput_t_per_day : (15 : ℝ) * 1440 / 1000 = 21.6 := by norm_num

theorem hydrostatic_pressure : (2400 : ℝ) * 9.81 * 0.02 = 470.88 := by norm_num

/-- Float equilibrium thickness squared (m²); h ∈ (6.7, 6.8) mm ⇔ h² ∈ (4.489e-5, 4.624e-5). -/
theorem float_thickness_squared :
    (6.7e-3 : ℝ) ^ 2 < 2 * 0.331 * 6530 / (9.81 * 2300 * (6530 - 2300)) ∧
      (2 : ℝ) * 0.331 * 6530 / (9.81 * 2300 * (6530 - 2300)) < (6.8e-3) ^ 2 := by
  constructor <;> norm_num

end WikiPhysics.FourcaultProcess
