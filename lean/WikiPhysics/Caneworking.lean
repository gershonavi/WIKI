import WikiPhysics.Basic

/-!
# Caneworking — viscosity at the working point, and the geometry of pulling cane

* Experimental axiom: NIST SRM 717a (borosilicate viscosity standard), certified
  log₁₀ η = 3.00 ± 0.14 (η in Pa·s) at 1065 °C — the "working point" (10³ Pa·s) at which a
  gather is shaped and cane is pulled. (A different row of the same certificate than the one
  used in `AnnealingGlass`.)
* Within: (i) the certified high-temperature Fulcher equation
  −2.5602 + 4852.2/(t − 192.462) — a consistency check, since the table is computed from
  it; (ii) the *independent* low-temperature fit −3.012 + 5495.3/(t − 148.1), measured by
  beam bending and parallel plates near 10¹¹ Pa·s and extrapolated over eight decades of
  viscosity, gives 2.98 — a real cross-check.
* Excluded: the certified value 133 °C cooler (4.00 at 932 °C), the softening point (6.6)
  and the melting viscosity (1.0).
* Calculations: d(log₁₀ η)/dt at 1065 °C (0.0063–0.0064 per °C); length of cane from a
  5 cm × 10 cm lump drawn to 7 mm (volume conservation, 510.2 cm); scale factor of the
  pattern (5/0.7); radiative cooling rate of a 3.5 mm-radius cane at 1000 K (11.6–11.7 K/s);
  number of 3 mm murrine with 0.5 mm kerf from a 15 cm cane (42).
-/

namespace WikiPhysics.Caneworking

axiom logEta1065 : ℝ
axiom srm717a_working_point : (pm 3.00 0.14).mem logEta1065

noncomputable def fulcherHigh (t : ℝ) : ℝ := -2.5602 + 4852.2 / (t - 192.462)
noncomputable def fulcherLow (t : ℝ) : ℝ := -3.012 + 5495.3 / (t - 148.1)

theorem certified_fit_within_error_bar : (pm 3.00 0.14).mem (fulcherHigh 1065) := by
  unfold fulcherHigh; constructor <;> norm_num

theorem low_temperature_fit_extrapolated_within_error_bar :
    (pm 3.00 0.14).mem (fulcherLow 1065) := by
  unfold fulcherLow; constructor <;> norm_num

theorem cooler_row_excluded : ¬ (pm 3.00 0.14).mem (4.00 : ℝ) := by
  rintro ⟨_, h⟩; norm_num at h

theorem softening_point_excluded : ¬ (pm 3.00 0.14).mem (6.6 : ℝ) := by
  rintro ⟨_, h⟩; norm_num at h

theorem melting_viscosity_excluded : ¬ (pm 3.00 0.14).mem (1.0 : ℝ) := by
  rintro ⟨h, _⟩; norm_num at h

/-- Slope of the Fulcher curve, B/(t − T₀)², at 1065 °C. -/
theorem fulcher_slope_window :
    (0.0063 : ℝ) < 4852.2 / (1065 - 192.462) ^ 2 ∧ (4852.2 : ℝ) / (1065 - 192.462) ^ 2 < 0.0064 := by
  constructor <;> norm_num

/-- Volume conservation: L = D₀² L₀ / d² (cm); π cancels. -/
theorem cane_length : (510 : ℝ) < 2.5 ^ 2 * 10 / 0.35 ^ 2 ∧ (2.5 : ℝ) ^ 2 * 10 / 0.35 ^ 2 < 510.3 := by
  constructor <;> norm_num

theorem thread_shrinks : (2 : ℝ) * (0.7 / 5) = 0.28 := by norm_num

/-- Radiative cooling rate (K/s): ε σ T⁴ · (2/r) / (ρ c). -/
theorem radiative_cooling_rate :
    11.6 < 0.9 * 5.670374419e-8 * (1000 : ℝ) ^ 4 * 2 / 3.5e-3 / (2500 * 1000) ∧
      0.9 * 5.670374419e-8 * (1000 : ℝ) ^ 4 * 2 / 3.5e-3 / (2500 * 1000) < 11.7 := by
  constructor <;> norm_num

theorem murrine_count : (42 : ℝ) ≤ 150 / (3 + 0.5) ∧ (150 : ℝ) / (3 + 0.5) < 43 := by
  constructor <;> norm_num

end WikiPhysics.Caneworking
