import WikiPhysics.Basic

/-!
# Low emissivity — radiation across a window gap, silver films, the solar constant

* Experimental axiom: the total solar irradiance at 1 AU near solar minimum,
  1360.8 ± 0.5 W/m² (Kopp & Lean, Geophys. Res. Lett. 38, L01706 (2011), from SORCE/TIM).
* Within (honest note: the IAU 2015 nominal effective temperature 5772 K was itself chosen to
  be consistent with a total solar irradiance of about 1361 W/m², so this is a consistency
  check, not an independent prediction): σT⁴(R☉/AU)² with σ = 5.670374419e-8 (exact SI),
  T = 5772 K, R☉ = 6.957e8 m, AU = 1.495978707e11 m gives 1361.16 W/m².
* Excluded: the old WMO "solar constant" 1367 W/m², the 1971 NASA value 1353 W/m², and a
  5800 K blackbody sun (≈ 1388 W/m²).
* Calculations: Wien peak at 290 K; radiative coefficient 4σT³ at 283 K and the two-plate
  exchange factor 1/(1/ε₁ + 1/ε₂ − 1) for ε = 0.84 and 0.04; U-values of double glazing;
  absorptance 2g/(1 + g)² of a thin silver sheet with R_s = 4 Ω/□ (g = Z₀/2R_s) and its
  radio shielding (1 + g)²; the 97 % reflectance of aluminium foil from Kirchhoff's law.
-/

namespace WikiPhysics.LowEmissivity

axiom tsi : ℝ
axiom kopp_lean_tsi : (pm 1360.8 0.5).mem tsi

theorem blackbody_sun_within_error_bar :
    (pm 1360.8 0.5).mem ((5.670374419e-8 : ℝ) * 5772 ^ 4 * (6.957e8 / 1.495978707e11) ^ 2) := by
  unfold pm Bar.mem; constructor <;> norm_num

theorem wmo_1367_excluded : ¬ (pm 1360.8 0.5).mem (1367 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨_, h⟩; norm_num at h

theorem nasa_1353_excluded : ¬ (pm 1360.8 0.5).mem (1353 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨h, _⟩; norm_num at h

theorem sun_5800K_excluded :
    ¬ (pm 1360.8 0.5).mem ((5.670374419e-8 : ℝ) * 5800 ^ 4 * (6.957e8 / 1.495978707e11) ^ 2) := by
  unfold pm Bar.mem; rintro ⟨_, h⟩; norm_num at h

theorem wien_peak : (9.99 : ℝ) < 2897.77 / 290 ∧ (2897.77 : ℝ) / 290 < 10.0 := by
  constructor <;> norm_num

theorem radiative_coefficient :
    (5.14 : ℝ) < 4 * 5.670374419e-8 * 283 ^ 3 ∧ (4 : ℝ) * 5.670374419e-8 * 283 ^ 3 < 5.15 := by
  constructor <;> norm_num

theorem exchange_factors :
    (0.724 : ℝ) < 1 / (1 / 0.84 + 1 / 0.84 - 1) ∧ (1 : ℝ) / (1 / 0.84 + 1 / 0.84 - 1) < 0.725 ∧
      (0.0396 : ℝ) < 1 / (1 / 0.84 + 1 / 0.04 - 1) ∧ (1 : ℝ) / (1 / 0.84 + 1 / 0.04 - 1) < 0.0397 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- U = 1/(R_si + R_se + R_glass + 1/(h_rad + k/d)). -/
theorem u_values :
    (2.72 : ℝ) < 1 / (0.13 + 0.04 + 0.008 + 1 / (5.1408 * 0.72414 + 0.025 / 0.016)) ∧
      (1 : ℝ) / (0.13 + 0.04 + 0.008 + 1 / (5.1408 * 0.72414 + 0.025 / 0.016)) < 2.73 ∧
      (1.00 : ℝ) < 1 / (0.13 + 0.04 + 0.008 + 1 / (5.1408 * 0.039698 + 0.0163 / 0.016)) ∧
      (1 : ℝ) / (0.13 + 0.04 + 0.008 + 1 / (5.1408 * 0.039698 + 0.0163 / 0.016)) < 1.01 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Thin sheet, g = Z₀/(2 R_s) = 376.73/8: absorptance 2g/(1+g)², shielding (1+g)². -/
theorem silver_sheet :
    (0.0407 : ℝ) < 2 * (376.73 / 8) / (1 + 376.73 / 8) ^ 2 ∧
      (2 : ℝ) * (376.73 / 8) / (1 + 376.73 / 8) ^ 2 < 0.0408 ∧
      (2300 : ℝ) < (1 + 376.73 / 8) ^ 2 ∧ (1 + 376.73 / 8 : ℝ) ^ 2 < 2320 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem foil_reflectance : (1 : ℝ) - 0.03 = 0.97 := by norm_num

end WikiPhysics.LowEmissivity
