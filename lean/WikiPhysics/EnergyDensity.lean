import WikiPhysics.Basic

/-!
# Energy density

Checks for the Hebrew article "צפיפות אנרגיה":

* unit conversions used in the tables (1 kWh = 3.6 MJ; MJ/L = GJ/m³; MJ/kg → Wh/kg);
* volumetric = specific energy × mass density (gasoline, liquid hydrogen);
* field energy densities `ε₀E²/2` (air breakdown, 40 J/m³) and `B²/2μ₀` (1 T: 0.4 MJ/m³),
  with ε₀ and μ₀ as measured axioms (CODATA 2022);
* mass–energy: `c²` in MJ/kg, and the fraction of rest energy released by fission and fusion;
* the dam row: `g h` for 100 m;
* elastic resilience `σ²/2E` for the rows of the mechanical table, including two rows that
  do not follow from their own inputs (pine, acetal);
* the "2 % of the range" claim with and without drivetrain efficiency.
-/

namespace WikiPhysics.EnergyDensity

open WikiPhysics

/-! ## Units -/

theorem kWh_MJ : (1000 : ℝ) * 3600 / 1e6 = 3.6 := by norm_num

/-- 46.4 MJ/kg = 12 888.9 Wh/kg. -/
theorem gasoline_Wh : (12888.8 : ℝ) < 46.4e6 / 3600 ∧ 46.4e6 / 3600 < (12889 : ℝ) := by
  constructor <;> norm_num

/-- Hydrogen HHV 141.86 MJ/kg = 39 405.6 Wh/kg. -/
theorem hydrogen_Wh : (39405.5 : ℝ) < 141.86e6 / 3600 ∧ 141.86e6 / 3600 < (39405.6 : ℝ) := by
  constructor <;> norm_num

/-- Volumetric energy density = specific energy × density. -/
theorem volumetric (s ρ m : ℝ) (hm : m ≠ 0) (hρ : ρ ≠ 0) : (s * m) / (m / ρ) = s * ρ := by
  field_simp

/-- Gasoline: 46.4 MJ/kg × 0.737 kg/L ≈ 34.2 MJ/L. -/
theorem gasoline_vol : (34.1 : ℝ) < 46.4 * 0.737 ∧ (46.4 : ℝ) * 0.737 < 34.3 := by
  constructor <;> norm_num

/-- Liquid hydrogen: 141.86 MJ/kg × 0.0708 kg/L ≈ 10.04 MJ/L. -/
theorem lh2_vol : (10.0 : ℝ) < 141.86 * 0.0708 ∧ (141.86 : ℝ) * 0.0708 < 10.1 := by
  constructor <;> norm_num

/-- Hydrogen in a fuel cell: ΔG (113 or 118 MJ/kg) is below the lower heating value (120). -/
theorem hydrogen_gibbs : (113 : ℝ) < 118 ∧ (118 : ℝ) < 119.93 := by
  constructor <;> norm_num

/-! ## Fields -/

/-- Vacuum permittivity, F/m (measured since the 2019 SI). -/
axiom eps0 : ℝ
/-- CODATA 2022: ε₀ = 8.8541878188(14) × 10⁻¹² F/m. -/
axiom eps0_bar : (pm 8.8541878188e-12 0.0000000014e-12).mem eps0

/-- Vacuum permeability, N/A². -/
axiom mu0 : ℝ
/-- CODATA 2022: μ₀ = 1.25663706127(20) × 10⁻⁶ N/A². -/
axiom mu0_bar : (pm 1.25663706127e-6 0.00000000020e-6).mem mu0

/-- At the breakdown field of air, 3 MV/m, the stored energy is only about 40 J/m³. -/
theorem air_breakdown : 39.8 < eps0 * (3e6) ^ 2 / 2 ∧ eps0 * (3e6) ^ 2 / 2 < 39.9 := by
  obtain ⟨h1, h2⟩ := eps0_bar
  simp only [pm] at h1 h2
  constructor <;> norm_num <;> linarith

/-- In a field of 1 T the magnetic energy density (= magnetic pressure) is ≈ 0.398 MJ/m³. -/
theorem one_tesla : 397000 < (1 : ℝ) ^ 2 / (2 * mu0) ∧ (1 : ℝ) ^ 2 / (2 * mu0) < 398000 := by
  obtain ⟨h1, h2⟩ := mu0_bar
  simp only [pm] at h1 h2
  have hp : 0 < 2 * mu0 := by linarith
  constructor
  · rw [lt_div_iff₀ hp]; linarith
  · rw [div_lt_iff₀ hp]; linarith

/-- An LHC dipole (8.33 T): about 27.6 MJ/m³, i.e. ≈ 270 atmospheres of magnetic pressure. -/
theorem lhc_dipole :
    27.5e6 < (8.33 : ℝ) ^ 2 / (2 * mu0) ∧ (8.33 : ℝ) ^ 2 / (2 * mu0) < 27.7e6 := by
  obtain ⟨h1, h2⟩ := mu0_bar
  simp only [pm] at h1 h2
  have hp : 0 < 2 * mu0 := by linarith
  constructor
  · rw [lt_div_iff₀ hp]; linarith
  · rw [div_lt_iff₀ hp]; linarith

/-- The two parts of `u = ε₀E²/2 + B²/2μ₀` are equal for a plane wave (B = E/c, ε₀μ₀c² = 1). -/
theorem plane_wave_equal (ε μ cc E : ℝ) (hμ : μ ≠ 0) (hc : cc ≠ 0) (h : ε * μ * cc ^ 2 = 1) :
    ε * E ^ 2 / 2 = (E / cc) ^ 2 / (2 * μ) := by
  have hε : ε = 1 / (μ * cc ^ 2) := by
    rw [eq_div_iff (mul_ne_zero hμ (pow_ne_zero 2 hc))]; linear_combination h
  rw [hε]; field_simp <;> ring

/-! ## Mass–energy -/

/-- c² = 89 875 517 873 681 764 J/kg, i.e. 8.988 × 10¹⁰ MJ/kg. -/
theorem c_sq : c ^ 2 = 89875517873681764 := by norm_num [c]

/-- The same in watt-hours: ≈ 2.4965 × 10¹³ Wh/kg (25 TWh/kg). -/
theorem c_sq_Wh : (2.4965e13 : ℝ) < c ^ 2 / 3600 ∧ c ^ 2 / 3600 < (2.4966e13 : ℝ) := by
  rw [c_sq]; constructor <;> norm_num

/-- Fission (80.62 TJ/kg of uranium in a breeder) releases about 0.09 % of the rest energy. -/
theorem fission_fraction : (0.0008 : ℝ) < 80.62e12 / c ^ 2 ∧ 80.62e12 / c ^ 2 < (0.001 : ℝ) := by
  rw [c_sq]; constructor <;> norm_num

/-- D–T fusion (337.4 TJ/kg) releases 0.375 %; burning hydrogen to helium (639.8 TJ/kg) 0.71 %. -/
theorem fusion_fraction :
    (0.0037 : ℝ) < 337.387388e12 / c ^ 2 ∧ 337.387388e12 / c ^ 2 < (0.0038 : ℝ) ∧
    (0.0071 : ℝ) < 639.78032e12 / c ^ 2 ∧ 639.78032e12 / c ^ 2 < (0.0072 : ℝ) := by
  rw [c_sq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-- Chemical energy: gasoline's 46.4 MJ/kg is 5 × 10⁻¹⁰ of its rest energy. -/
theorem gasoline_fraction : (5.1e-10 : ℝ) < 46.4e6 / c ^ 2 ∧ 46.4e6 / c ^ 2 < (5.2e-10 : ℝ) := by
  rw [c_sq]; constructor <;> norm_num

/-! ## Reactor core and dam -/

/-- 3000 MW thermal in 30 m³ (core) and 300 m³ (primary circuit): 100 and 10 MW/m³. -/
theorem reactor_density : (3000 : ℝ) / 30 = 100 ∧ (3000 : ℝ) / 300 = 10 := by
  constructor <;> norm_num

/-- Water behind a 100 m dam: g h = 981 J/kg = 0.000981 MJ/kg = 0.272 Wh/kg. -/
theorem dam : (9.81 : ℝ) * 100 / 1e6 = 0.000981 ∧
    (0.2724 : ℝ) < 9.81 * 100 / 3600 ∧ (9.81 : ℝ) * 100 / 3600 < 0.2726 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

/-! ## Elastic resilience `σ²/2E` (MPa² / MPa = MJ/m³ = kJ/L; ×1000 for J/L) -/

/-- Area under a linear stress–strain line up to stress σ: `σ ε/2 = σ²/(2E)`. -/
theorem resilience (σ E : ℝ) (hE : E ≠ 0) : σ * (σ / E) / 2 = σ ^ 2 / (2 * E) := by
  field_simp <;> ring

/-- Maximum elastic strain is strength / stiffness (not stiffness / strength). -/
theorem max_strain (σ E : ℝ) (hE : E ≠ 0) : E * (σ / E) = σ := by
  field_simp

/-- Spring steel A228: σ = 2170–2410 MPa, E = 210 GPa → 11.2–13.8 MJ/m³ (kJ/L). -/
theorem steel_a228 : (11.2 : ℝ) < 2170 ^ 2 / (2 * 210000) ∧ (2410 : ℝ) ^ 2 / (2 * 210000) < 13.9 := by
  constructor <;> norm_num

/-- Al 6061-T6: 276²/(2·68 900) ≈ 0.553 kJ/L = 553 J/L; ÷ 2.70 kg/L ≈ 205 J/kg. -/
theorem al6061 : (0.552 : ℝ) < 276 ^ 2 / (2 * 68900) ∧ (276 : ℝ) ^ 2 / (2 * 68900) < 0.553 ∧
    (204 : ℝ) < 552.8 / 2.70 ∧ (552.8 : ℝ) / 2.70 < 205 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-- Mild steel 1018: 370²/(2·205 000) ≈ 0.334 kJ/L; ÷ 7.87 ≈ 42.4 J/kg. -/
theorem steel_1018 : (0.333 : ℝ) < 370 ^ 2 / (2 * 205000) ∧ (370 : ℝ) ^ 2 / (2 * 205000) < 0.334 := by
  constructor <;> norm_num

/-- Copper: 220²/(2·117 000) ≈ 0.207 kJ/L. -/
theorem copper : (0.206 : ℝ) < 220 ^ 2 / (2 * 117000) ∧ (220 : ℝ) ^ 2 / (2 * 117000) < 0.207 := by
  constructor <;> norm_num

/-- Eastern white pine, from the table's own inputs (41.4 MPa, 8.30 GPa): ≈ 103 J/L, not 11.1. -/
theorem pine_inconsistent : (0.103 : ℝ) < 41.4 ^ 2 / (2 * 8300) ∧
    (41.4 : ℝ) ^ 2 / (2 * 8560) < 0.101 ∧ (41.4 : ℝ) ^ 2 / (2 * 8560) > 0.0111 * 9 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

/-- Pine per kilogram (0.350 kg/L): ≈ 286–295 J/kg, not 31.8–32.8. -/
theorem pine_per_kg : (285 : ℝ) < 100.1 / 0.350 ∧ (103.3 : ℝ) / 0.350 < 296 := by
  constructor <;> norm_num

/-- Acetal (POM): 65²/(2·2800) ≈ 754 J/L. The table divides by 0.831 kg/L — the density of the
liquid 1,1-diethoxyethane — giving 908 J/kg; with POM's 1.41 kg/L it is ≈ 535 J/kg. -/
theorem acetal : (0.754 : ℝ) < 65 ^ 2 / (2 * 2800) ∧ (65 : ℝ) ^ 2 / (2 * 2800) < 0.755 ∧
    (907 : ℝ) < 754.5 / 0.831 ∧ (534 : ℝ) < 754.5 / 1.41 ∧ (754.5 : ℝ) / 1.41 < 536 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-! ## Battery car vs gasoline car -/

/-- Same mass, ignoring efficiency: 0.36–0.875 MJ/kg against 46.4 gives 0.8–1.9 % ("2 %"). -/
theorem range_naive : (0.36 : ℝ) / 46.4 < 0.008 ∧ (0.018 : ℝ) < 0.875 / 46.4 ∧ (0.875 : ℝ) / 46.4 < 0.019 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

/-- With ~90 % battery-to-wheel and ~25 % tank-to-wheel efficiency the ratio is 2.8–6.8 %. -/
theorem range_efficiency : (0.027 : ℝ) < 0.36 * 0.9 / (46.4 * 0.25) ∧
    (0.875 : ℝ) * 0.9 / (46.4 * 0.25) < 0.068 ∧ (0.067 : ℝ) < 0.875 * 0.9 / (46.4 * 0.25) := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

/-! ## Heating values and Gibbs energy of hydrogen -/

/-- HHV − LHV of hydrogen: 141.86 − 119.93 = 21.93 MJ/kg. One kilogram of H₂ (2.016 g/mol) gives
18.015/2.016 ≈ 8.94 kg of water, whose latent heat at 25 °C (2.442 MJ/kg) is ≈ 21.8 MJ. -/
theorem hhv_minus_lhv : (141.86 : ℝ) - 119.93 = 21.93 ∧
    (21.8 : ℝ) < 18.015 / 2.016 * 2.442 ∧ (18.015 : ℝ) / 2.016 * 2.442 < 21.9 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

/-- ΔG of 2H₂ + O₂ per kilogram of hydrogen: 237.13 kJ/mol (liquid water) → 117.6 MJ/kg,
228.59 kJ/mol (vapour) → 113.4 MJ/kg; ΔH = 285.83 kJ/mol → 141.8 MJ/kg (HHV). -/
theorem hydrogen_per_kg :
    (117.5 : ℝ) < 237.13 / 2.016 ∧ (237.13 : ℝ) / 2.016 < 117.7 ∧
    (113.3 : ℝ) < 228.59 / 2.016 ∧ (228.59 : ℝ) / 2.016 < 113.5 ∧
    (141.7 : ℝ) < 285.83 / 2.016 ∧ (285.83 : ℝ) / 2.016 < 141.9 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-- Diesel as CH₁.₉ (13.92 g per carbon) needs 1 + 1.9/4 = 1.475 mol O₂ = 47.2 g; air is 23.2 %
oxygen by mass, so ≈ 14.6 kg of air per kg of fuel ("≈ 15 kg"). -/
theorem diesel_air : (14.5 : ℝ) < (1 + 1.9 / 4) * 32 / 0.232 / (12.011 + 1.9 * 1.008) ∧
    (1 + 1.9 / 4) * 32 / 0.232 / (12.011 + 1.9 * 1.008) < (14.7 : ℝ) := by
  constructor <;> norm_num

end WikiPhysics.EnergyDensity
