import WikiPhysics.Basic

/-!
# Joseph Black — latent heat of fusion of ice

* Experimental axiom: Osborne, J. Res. NBS 23, 643 (1939): 333.5 ± 0.2 int. J/g = 333.555 ± 0.2 J/g.
* Theory: Clapeyron with the IAPWS melting-curve slope: L = T |Δv| |dp/dT| = 273.15 × 9.070 × 10⁻⁵ × 1.3457 × 10⁷
  = 333.39 J/g — inside.
* Excluded: Black's melting-time estimate (140 °F-degrees → 325.6 J/g), his 176 °F mixing estimate (334.9 J/g),
  and no latent heat at all.
-/

namespace WikiPhysics.JosephBlack

axiom Lf : ℝ
axiom Lf_measured : (pm 333.555 0.2).mem Lf

theorem clapeyron_within_error_bar : (pm 333.555 0.2).mem (273.15 * 9.070e-5 * 1.3457e7 / 1000) := by
  constructor <;> norm_num

theorem black_melting_time_excluded : ¬ (pm 333.555 0.2).mem (140 * 5 / 9 * 4.186) := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem black_mixing_excluded : ¬ (pm 333.555 0.2).mem ((176 - 32) * 5 / 9 * 4.186) := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem no_latent_heat_excluded : ¬ (pm 333.555 0.2).mem 0 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

/-- Fixed air: CO₂ is 44.0 % of chalk (CaCO₃) and 52.2 % of magnesia alba (MgCO₃). -/
theorem fixed_air : (0.4397 : ℝ) < 44.01 / 100.09 ∧ (44.01 : ℝ) / 100.09 < 0.4398 ∧
    (0.5220 : ℝ) < 44.01 / 84.31 ∧ (44.01 : ℝ) / 84.31 < 0.5221 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Water 100 °F + mercury 150 °F: equal volumes give 115.6 °F, equal masses only 101.6 °F. -/
theorem mixing : (115.5 : ℝ) < (100 + 0.4525 * 150) / 1.4525 ∧ (100 + 0.4525 * 150) / 1.4525 < (115.6 : ℝ) ∧
    (101.6 : ℝ) < (100 * 4.184 + 150 * 0.1395) / (4.184 + 0.1395) ∧
    (100 * 4.184 + 150 * 0.1395) / (4.184 + 0.1395) < (101.7 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Watt's condenser: about 18 kg of cooling water (heated by 30 K) per kg of steam. -/
theorem condenser : (17.9 : ℝ) < 2257 / (4.186 * 30) ∧ (2257 : ℝ) / (4.186 * 30) < 18.0 := by
  constructor <;> norm_num

end WikiPhysics.JosephBlack
