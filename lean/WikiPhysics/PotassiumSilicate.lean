import WikiPhysics.Basic

/-!
# Potassium silicate — stoichiometry, waterglass ratios, natural ⁴⁰K activity

* Experimental axiom: the standard atomic weight of potassium, Ar(K) = 39.0983 ± 0.0001
  (CIAAW/IUPAC).
* Within (honest note: a consistency check with the IUPAC isotopic abundances and AME masses,
  not an independent measurement): 0.932581·m(³⁹K) + 0.000117·m(⁴⁰K) + 0.067302·m(⁴¹K).
* Excluded: pure ³⁹K (38.964), the round value 39 and Ar(Ca) = 40.078.
* Calculations: molar mass of K₂SiO₃ for every Ar(K) in the bar (154.278 ± 0.001) and its
  potassium mass fraction (≈ 0.5069); weight-to-molar ratio conversion of a 2.5 waterglass
  (≈ 3.92); specific activity of natural potassium from ⁴⁰K (T½ = 1.248 Gyr, abundance
  1.17 × 10⁻⁴): between 31.6 and 31.8 Bq per gram (with the Mathlib bounds on ln 2).
-/

namespace WikiPhysics.PotassiumSilicate

axiom arK : ℝ
axiom ciaaw_potassium : (pm 39.0983 0.0001).mem arK

def isotopicMean : ℝ :=
  0.932581 * 38.9637064864 + 0.000117 * 39.963998166 + 0.067302 * 40.9618252579

theorem isotopic_mean_within_error_bar : (pm 39.0983 0.0001).mem isotopicMean := by
  unfold isotopicMean pm Bar.mem; constructor <;> norm_num

theorem abundances_sum_to_one : (0.932581 : ℝ) + 0.000117 + 0.067302 = 1 := by norm_num

theorem pure_k39_excluded : ¬ (pm 39.0983 0.0001).mem (38.9637064864 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨h, _⟩; norm_num at h

theorem round_39_excluded : ¬ (pm 39.0983 0.0001).mem (39 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨h, _⟩; norm_num at h

theorem calcium_excluded : ¬ (pm 39.0983 0.0001).mem (40.078 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨_, h⟩; norm_num at h

/-- Molar mass of K₂SiO₃ (Ar(Si) = 28.085, Ar(O) = 15.999) for every Ar(K) in the bar. -/
theorem k2sio3_molar_mass :
    (154.2775 : ℝ) ≤ 2 * arK + 28.085 + 3 * 15.999 ∧ 2 * arK + 28.085 + 3 * 15.999 ≤ 154.2797 := by
  obtain ⟨h1, h2⟩ := ciaaw_potassium
  constructor <;> linarith

/-- Potassium mass fraction of K₂SiO₃, central values: between 0.5068 and 0.5069. -/
theorem potassium_fraction :
    (0.5068 : ℝ) < 2 * 39.0983 / (2 * 39.0983 + 28.085 + 3 * 15.999) ∧
      (2 : ℝ) * 39.0983 / (2 * 39.0983 + 28.085 + 3 * 15.999) < 0.5069 := by
  constructor <;> norm_num

/-- Weight ratio 2.5 SiO₂ : K₂O corresponds to a molar ratio between 3.91 and 3.92. -/
theorem waterglass_ratio :
    (3.91 : ℝ) < 2.5 * (2 * 39.0983 + 15.999) / (28.085 + 2 * 15.999) ∧
      (2.5 : ℝ) * (2 * 39.0983 + 15.999) / (28.085 + 2 * 15.999) < 3.92 := by
  constructor <;> norm_num

/-- Specific activity of natural potassium: λN with λ = ln 2 / T½, N(⁴⁰K) per gram. -/
theorem k40_activity :
    (31.6 : ℝ) < Real.log 2 / (1.248e9 * 3.15576e7) * (1.17e-4 * 6.02214076e23 / 39.0983) ∧
      Real.log 2 / (1.248e9 * 3.15576e7) * (1.17e-4 * 6.02214076e23 / 39.0983) < 31.8 := by
  have a := Real.log_two_gt_d9
  have b := Real.log_two_lt_d9
  constructor
  · rw [div_mul_eq_mul_div, lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_mul_eq_mul_div, div_lt_iff₀ (by norm_num)]; nlinarith

end WikiPhysics.PotassiumSilicate
