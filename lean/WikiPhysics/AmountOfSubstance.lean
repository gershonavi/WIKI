import WikiPhysics.Basic

/-!
# כמות חומר (Amount of substance)

`n = N / N_A`, molar mass `M = m/n`, molar volume `V_m = RT/p`, the Faraday constant
`F = e N_A`, Dulong–Petit `C_m ≈ 3R`, and the worked examples of the article.
-/

namespace WikiPhysics.AmountOfSubstance
open WikiPhysics

/-- 100 g of water (M = 18.015 g/mol) is 5.5509 mol. -/
theorem water_100g : 5.5508 < (100 : ℝ) / 18.015 ∧ (100 : ℝ) / 18.015 < 5.5510 := by
  constructor <;> norm_num

/-- Molar volume of an ideal gas at 0 °C and 1 atm: `RT/p ≈ 22.414` L. -/
theorem molar_volume_stp : 22.413e-3 < R * 273.15 / 101325 ∧ R * 273.15 / 101325 < 22.415e-3 := by
  unfold R kB NA
  constructor <;> norm_num

/-- One cubic metre of ideal gas at 0 °C and 1 atm is about 44.615 mol. -/
theorem mol_per_m3 : 44.61 < 101325 / (R * 273.15) ∧ 101325 / (R * 273.15) < 44.62 := by
  unfold R kB NA
  constructor <;> norm_num

/-- Loschmidt constant `p/(k_B T)` at 0 °C and 1 atm: 2.6868 × 10²⁵ m⁻³. -/
theorem loschmidt : 2.686e25 < 101325 / (kB * 273.15) ∧ 101325 / (kB * 273.15) < 2.687e25 := by
  unfold kB
  constructor <;> norm_num

/-- Faraday constant `F = e N_A ≈ 96485.33` C/mol (exact since 2019). -/
theorem faraday_const : 96485.3 < e * NA ∧ e * NA < 96485.4 := by
  unfold e NA
  constructor <;> norm_num

/-- 20 g NaCl (58.443 g/mol) in 100 g water (18.015 g/mol): mole fraction of NaCl ≈ 0.05807. -/
theorem nacl_fraction :
    (0.05806 : ℝ) < (20 / 58.443) / (20 / 58.443 + 100 / 18.015) ∧
    (20 / 58.443) / (20 / 58.443 + 100 / 18.015) < (0.05808 : ℝ) := by
  constructor <;> norm_num

/-- Vodka: 0.40 L ethanol (density 0.789 g/mL, 315.6 g, M = 46.07 g/mol) is 6.85 mol per litre
of solution, not 6.85/0.60 = 11.4 mol per litre of water. -/
theorem vodka : 6.84 < (0.40 * 789 : ℝ) / 46.07 ∧ (0.40 * 789 : ℝ) / 46.07 < 6.86 ∧
    11.4 < (0.40 * 789 : ℝ) / 46.07 / 0.60 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

/-- Dulong–Petit: the molar heat capacity of a solid element is about `3R ≈ 24.94` J/(mol K). -/
theorem dulong_petit : 24.94 < 3 * R ∧ 3 * R < 24.95 := by
  unfold R kB NA
  constructor <;> norm_num

/-- Iron (measured molar heat capacity, 25.10 J/(mol K), taken as 25.10 ± 0.2) agrees with
Dulong–Petit to within 2 %; diamond (6.11) does not. -/
axiom C_Fe : ℝ
axiom C_Fe_bar : (pm 25.10 0.2).mem C_Fe

theorem iron_within_2pct : |C_Fe - 3 * R| < 0.02 * (3 * R) := by
  obtain ⟨h1, h2⟩ := C_Fe_bar
  simp only [pm] at h1 h2
  unfold R kB NA
  rw [abs_lt]
  constructor <;> linarith

/-- 100 g of iron vs 100 g of gold: 1.791 mol vs 0.508 mol. -/
theorem iron_gold : 1.790 < (100 : ℝ) / 55.845 ∧ (100 : ℝ) / 55.845 < 1.791 ∧
    0.507 < (100 : ℝ) / 196.967 ∧ (100 : ℝ) / 196.967 < 0.508 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

end WikiPhysics.AmountOfSubstance
