import WikiPhysics.Basic

/-!
# Sodium silicate (water glass) — composition, carbon dioxide, hydrogen and the double layer

* Experimental axiom: the standard atomic weight of oxygen, which CIAAW/IUPAC gives as the
  interval [15.99903, 15.99977]. Honest note: the interval reflects natural variation of the
  oxygen isotopes in terrestrial materials, not a measurement uncertainty.
* Within (a consistency check of the representative isotopic composition and AME masses, not
  an independent measurement): 0.99757·m(¹⁶O) + 0.00038·m(¹⁷O) + 0.00205·m(¹⁸O) = 15.9994.
* Excluded: pure ¹⁶O, pure ¹⁸O and the round value 16.
* Calculations: the factor 1.032 between weight and molar SiO₂:Na₂O ratios; the Na₂O mass
  fraction of Na₂SiO₃; CO₂ released when a 3.3-ratio glass is melted from soda ash; hydrogen
  from silicon and caustic soda; ionic strength and Debye length of a 10 mM Na₂SiO₃ solution;
  the US-quart conversion of the Nautilus purchase.
-/

namespace WikiPhysics.SodiumSilicate

def oBar : Bar := ⟨15.99903, 15.99977⟩

axiom arO : ℝ
axiom ciaaw_oxygen : oBar.mem arO

def isotopicMean : ℝ := 0.99757 * 15.9949146 + 0.00038 * 16.9991317 + 0.00205 * 17.9991596

theorem isotopic_mean_within_error_bar : oBar.mem isotopicMean := by
  unfold isotopicMean oBar Bar.mem; constructor <;> norm_num

theorem abundances_sum_to_one : (0.99757 : ℝ) + 0.00038 + 0.00205 = 1 := by norm_num

theorem pure_o16_excluded : ¬ oBar.mem (15.9949146 : ℝ) := by
  unfold oBar Bar.mem; rintro ⟨h, _⟩; norm_num at h

theorem pure_o18_excluded : ¬ oBar.mem (17.9991596 : ℝ) := by
  unfold oBar Bar.mem; rintro ⟨_, h⟩; norm_num at h

theorem round_16_excluded : ¬ oBar.mem (16 : ℝ) := by
  unfold oBar Bar.mem; rintro ⟨_, h⟩; norm_num at h

/-- Weight ratio → molar ratio: multiply by M(Na₂O)/M(SiO₂) = 61.979/60.084 ≈ 1.032. -/
theorem molar_factor :
    (1.031 : ℝ) < 61.979 / 60.084 ∧ (61.979 / 60.084 : ℝ) < 1.032 := by
  constructor <;> norm_num

/-- Na₂SiO₃ is 50.7–50.8 % Na₂O by mass. -/
theorem metasilicate_na2o :
    (0.507 : ℝ) < 61.979 / (61.979 + 60.084) ∧ (61.979 / (61.979 + 60.084) : ℝ) < 0.508 := by
  constructor <;> norm_num

/-- Melting Na₂CO₃ + 3.3 SiO₂ releases 0.169–0.170 kg CO₂ per kg of glass. -/
theorem co2_per_kg :
    (0.169 : ℝ) < 44.009 / (61.979 + 3.3 * 60.084) ∧
    (44.009 / (61.979 + 3.3 * 60.084) : ℝ) < 0.170 := by
  constructor <;> norm_num

/-- Si + 2 NaOH + H₂O → Na₂SiO₃ + 2 H₂: 0.1435–0.1436 kg H₂ per kg Si. -/
theorem hydrogen_mass :
    (0.1435 : ℝ) < 2 * 2.01588 / 28.085 ∧ (2 * 2.01588 / 28.085 : ℝ) < 0.1436 := by
  constructor <;> norm_num

/-- …which is 1596–1597 litres at 0 °C and 1 atm. -/
theorem hydrogen_volume :
    (1596 : ℝ) < 1000 / 28.085 * 2 * 22.414 ∧ (1000 / 28.085 * 2 * 22.414 : ℝ) < 1597 := by
  constructor <;> norm_num

/-- Ionic strength of 10 mM Na₂SiO₃: ½(2·0.01·1² + 0.01·2²) = 0.03 mol/L. -/
theorem ionic_strength : (1 / 2 : ℝ) * (2 * 0.01 * 1 ^ 2 + 0.01 * 2 ^ 2) = 0.03 := by norm_num

/-- Debye length 0.304/√0.03 nm lies between 1.75 and 1.76 nm (checked by squaring). -/
theorem debye_length_sq :
    (1.75 : ℝ) ^ 2 < 0.304 ^ 2 / 0.03 ∧ (0.304 ^ 2 / 0.03 : ℝ) < 1.76 ^ 2 := by
  constructor <;> norm_num

/-- 140 US quarts are 132.5 L; 160 L would be 140 imperial quarts. -/
theorem nautilus_us_quarts : (140 : ℝ) * 0.946353 = 132.48942 := by norm_num
theorem nautilus_imperial_quarts : (140 : ℝ) * 1.1365 = 159.11 := by norm_num

end WikiPhysics.SodiumSilicate
