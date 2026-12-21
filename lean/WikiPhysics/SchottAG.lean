import WikiPhysics.Basic

/-!
# Schott AG — borosilicate glass, achromatic lenses, thermal shock and Zerodur

* Experimental axiom: the standard atomic weight of boron (the "boro" of borosilicate glass),
  which CIAAW/IUPAC gives as the interval [10.806, 10.821]. Honest note: the interval reflects
  natural variation of ¹⁰B/¹¹B in terrestrial boron, not a measurement uncertainty.
* Within (a consistency check of the representative isotopic composition and AME masses, not
  an independent measurement): 0.199·m(¹⁰B) + 0.801·m(¹¹B) = 10.811.
* Excluded: pure ¹⁰B, pure ¹¹B, the round value 11 and the value 10.8.
* Calculations: Abbe number of N-BK7 from Sellmeier indices; the powers of a 10-dioptre
  N-BK7/N-F2 achromat and the achromatic condition φ₁/V₁ + φ₂/V₂ = 0; the thermal-shock limit
  σ(1−ν)/(Eα) of soda-lime and borosilicate glass; growth of an 8.2 m mirror per kelvin for
  soda-lime, borosilicate and Zerodur; Schott's sales growth 1984–1998.
-/

namespace WikiPhysics.SchottAG

def bBar : Bar := ⟨10.806, 10.821⟩

axiom arB : ℝ
axiom ciaaw_boron : bBar.mem arB

def isotopicMean : ℝ := 0.199 * 10.0129369 + 0.801 * 11.0093052

theorem isotopic_mean_within_error_bar : bBar.mem isotopicMean := by
  unfold isotopicMean bBar Bar.mem; constructor <;> norm_num

theorem abundances_sum_to_one : (0.199 : ℝ) + 0.801 = 1 := by norm_num

theorem pure_b10_excluded : ¬ bBar.mem (10.0129369 : ℝ) := by
  unfold bBar Bar.mem; rintro ⟨h, _⟩; norm_num at h

theorem pure_b11_excluded : ¬ bBar.mem (11.0093052 : ℝ) := by
  unfold bBar Bar.mem; rintro ⟨_, h⟩; norm_num at h

theorem round_11_excluded : ¬ bBar.mem (11 : ℝ) := by
  unfold bBar Bar.mem; rintro ⟨_, h⟩; norm_num at h

theorem value_10_8_excluded : ¬ bBar.mem (10.8 : ℝ) := by
  unfold bBar Bar.mem; rintro ⟨h, _⟩; norm_num at h

/-- Abbe number of N-BK7: (n_d − 1)/(n_F − n_C) between 64.1 and 64.2. -/
theorem abbe_bk7 :
    (64.1 : ℝ) < (1.5168 - 1) / (1.5223765 - 1.5143224) ∧
    (1.5168 - 1) / (1.5223765 - 1.5143224 : ℝ) < 64.2 := by
  constructor <;> norm_num

/-- A 10-dioptre achromat of N-BK7 (V = 64.17) and N-F2 (V = 36.37): crown power 641.7/27.8. -/
theorem achromat_crown_power :
    (23.08 : ℝ) < 10 * 64.17 / (64.17 - 36.37) ∧ (10 * 64.17 / (64.17 - 36.37) : ℝ) < 23.09 := by
  constructor <;> norm_num

/-- The two powers add up to 10 dioptres and satisfy φ₁/V₁ + φ₂/V₂ = 0. -/
theorem achromat_condition :
    (10 * 64.17 / (64.17 - 36.37) : ℝ) + (-10 * 36.37 / (64.17 - 36.37)) = 10 ∧
    (10 * 64.17 / (64.17 - 36.37) : ℝ) / 64.17 + (-10 * 36.37 / (64.17 - 36.37)) / 36.37 = 0 := by
  constructor <;> norm_num

/-- Thermal-shock limit of soda-lime glass: 50 MPa·0.78/(70 GPa·9·10⁻⁶) ≈ 62 K. -/
theorem shock_soda_lime :
    (61.9 : ℝ) < 50e6 * 0.78 / (70e9 * 9e-6) ∧ (50e6 * 0.78 / (70e9 * 9e-6) : ℝ) < 62 := by
  constructor <;> norm_num

/-- Borosilicate glass (E = 64 GPa, α = 3.25·10⁻⁶): exactly 187.5 K, three times more. -/
theorem shock_borosilicate : (50e6 : ℝ) * 0.78 / (64e9 * 3.25e-6) = 187.5 := by norm_num

/-- Change of an 8.2 m diameter per kelvin, in micrometres. -/
theorem expansion_soda_lime : (9e-6 : ℝ) * 8.2e6 = 73.8 := by norm_num
theorem expansion_borosilicate : (3.25e-6 : ℝ) * 8.2e6 = 26.65 := by norm_num
theorem expansion_zerodur : (0.02e-6 : ℝ) * 8.2e6 = 0.164 := by norm_num

/-- DM 1.31 billion (1984) to 3 billion (1998): between 6.0 % and 6.1 % a year. -/
theorem sales_growth : (1.06 : ℝ) ^ 14 < 3 / 1.31 ∧ (3 / 1.31 : ℝ) < 1.061 ^ 14 := by
  constructor <;> norm_num

end WikiPhysics.SchottAG
