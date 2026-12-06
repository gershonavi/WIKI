import WikiPhysics.Basic

/-!
# Specific heat capacity — worked numbers

* Black's account of Fahrenheit's experiment: equal *volumes* of water (100 °F) and mercury (150 °F)
  reach 120 °F because 3 volumes of mercury hold the heat of 2 of water; equal *masses* would not;
* monatomic gases: c_V = (3/2)R/M (helium ≈ 3118 J/kg/K); nitrogen with 5 degrees of freedom;
* Dulong–Petit: 3R ≈ 24.94 J/mol/K, copper 3R/M ≈ 392 J/kg/K;
* c_p − c_V = α²T/(ρβ_T) for water (≈ 44 J/kg/K) and Mayer's relation R/M for air (≈ 287 J/kg/K);
* a kettle: 1.5 kg of water from 20 to 100 °C at 2 kW takes ≈ 251 s;
* the heat-capacity ratio of air: equipartition γ = 7/5 against Wong's speed of sound;
  γ = 9/7 (vibrations active) and γ = 5/3 (monatomic) are excluded.
-/

namespace WikiPhysics.SpecificHeatCapacity

/-- Mixing with heat capacities in ratio 2 : 3 (water : mercury per volume, equal volumes)
gives (2·100 + ... ) — in general T_f = (C₁T₁ + C₂T₂)/(C₁ + C₂); with C_Hg/C_w = 2/3: 120 °F. -/
theorem black_equal_volumes : (1 * 100 + (2 / 3) * 150) / (1 + 2 / 3 : ℝ) = 120 := by norm_num

/-- With equal *masses* (c_Hg/c_w = 0.1395/4.184) the mixture ends in (101.6, 101.7) °F, not 120. -/
theorem black_equal_masses : (101.6 : ℝ) < (4.184 * 100 + 0.1395 * 150) / (4.184 + 0.1395) ∧
    (4.184 * 100 + 0.1395 * 150) / (4.184 + 0.1395) < (101.7 : ℝ) := by
  constructor <;> norm_num

/-- Helium: (3/2) R / 0.004 kg/mol ∈ (3117, 3119) J/kg/K. -/
theorem helium_cv : (3117 : ℝ) < 3 / 2 * R / 0.004 ∧ 3 / 2 * R / 0.004 < (3119 : ℝ) := by
  unfold R kB NA; constructor <;> norm_num

/-- Nitrogen at room temperature, 5 quadratic degrees of freedom: (5/2)R ∈ (20.78, 20.79). -/
theorem nitrogen_cv_molar : (20.78 : ℝ) < 5 / 2 * R ∧ 5 / 2 * R < (20.79 : ℝ) := by
  unfold R kB NA; constructor <;> norm_num

/-- Dulong–Petit: 3R ∈ (24.94, 24.95) J/mol/K; for copper (M = 63.546 g/mol), 3R/M ∈ (392, 393) J/kg/K. -/
theorem dulong_petit : (24.94 : ℝ) < 3 * R ∧ 3 * R < (24.95 : ℝ) ∧
    (392 : ℝ) < 3 * R / 0.063546 ∧ 3 * R / 0.063546 < (393 : ℝ) := by
  unfold R kB NA; refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Water at 25 °C: α = 2.57 × 10⁻⁴ K⁻¹, β_T = 4.52 × 10⁻¹⁰ Pa⁻¹, ρ = 997 kg/m³:
c_p − c_V = α²T/(ρβ_T) ∈ (43, 44) J/kg/K. -/
theorem water_cp_minus_cv : (43 : ℝ) < (2.57e-4) ^ 2 * 298.15 / (997 * 4.52e-10) ∧
    (2.57e-4 : ℝ) ^ 2 * 298.15 / (997 * 4.52e-10) < 44 := by
  constructor <;> norm_num

/-- Mayer's relation per kilogram for air: R/M ∈ (287.0, 287.1) J/kg/K. -/
theorem air_mayer : (287.0 : ℝ) < R / 0.028965 ∧ R / 0.028965 < (287.1 : ℝ) := by
  unfold R kB NA; constructor <;> norm_num

/-- Kettle: 1.5 × 4184 × 80 J at 2000 W = 251.04 s. -/
theorem kettle : (1.5 : ℝ) * 4184 * 80 / 2000 = 251.04 := by norm_num

/-! ## γ of air from the speed of sound -/

/-- c² = γ R T / M for dry air at 0 °C. -/
noncomputable def c2 (γ : ℝ) : ℝ := γ * R * 273.15 / 0.028965

/-- Wong (1986): speed of sound in dry air at 0 °C = 331.29 ± 0.04 m/s. -/
axiom cAir : ℝ
axiom cAir_measured : (pm 331.29 0.04).mem cAir

/-- Equipartition with 3 translational + 2 rotational degrees of freedom: γ = (5+2)/5 = 7/5. -/
theorem equipartition_within_error_bar : (pm 331.29 0.04).mem (Real.sqrt (c2 (7 / 5))) := by
  have hc : (109726.6 : ℝ) < c2 (7 / 5) ∧ c2 (7 / 5) < 109779.5 := by
    unfold c2 R kB NA; constructor <;> norm_num
  obtain ⟨h1, h2⟩ := hc
  constructor
  · change (331.29 : ℝ) - 0.04 ≤ _
    exact ((Real.lt_sqrt (by norm_num)).mpr (by nlinarith)).le
  · change _ ≤ (331.29 : ℝ) + 0.04
    exact ((Real.sqrt_lt' (by norm_num)).mpr (by nlinarith)).le

/-- If the vibration were active (7 degrees of freedom), γ = 9/7 and c < 318 m/s: excluded. -/
theorem vibration_active_excluded : ¬ (pm 331.29 0.04).mem (Real.sqrt (c2 (9 / 7))) := by
  have hc : c2 (9 / 7) < 318 ^ 2 := by unfold c2 R kB NA; norm_num
  have hlt : Real.sqrt (c2 (9 / 7)) < 318 := (Real.sqrt_lt' (by norm_num)).mpr hc
  rintro ⟨h1, _⟩
  change (331.29 : ℝ) - 0.04 ≤ _ at h1
  linarith

/-- A monatomic gas of the same molar mass (γ = 5/3) would give c > 360 m/s: excluded. -/
theorem monatomic_excluded : ¬ (pm 331.29 0.04).mem (Real.sqrt (c2 (5 / 3))) := by
  have hc : (360 : ℝ) ^ 2 < c2 (5 / 3) := by unfold c2 R kB NA; norm_num
  have hgt : (360 : ℝ) < Real.sqrt (c2 (5 / 3)) := (Real.lt_sqrt (by norm_num)).mpr hc
  rintro ⟨_, h2⟩
  change _ ≤ (331.29 : ℝ) + 0.04 at h2
  linarith

end WikiPhysics.SpecificHeatCapacity
