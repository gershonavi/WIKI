import WikiPhysics.Basic

/-!
# Norwich School of glass-painting — iron-oxide paint and silver stain

* Experimental axiom: the standard atomic weight of iron, Ar(Fe) = 55.845 ± 0.002
  (CIAAW/IUPAC). The black linework of the Norwich glass painters is an iron-oxide paint.
* Within (honest note: a consistency check with the IUPAC isotopic abundances and AME masses,
  not an independent measurement): the abundance-weighted mean of ⁵⁴Fe, ⁵⁶Fe, ⁵⁷Fe, ⁵⁸Fe.
* Excluded: pure ⁵⁶Fe (55.9349), the round value 56 and the rounded 55.85.
* Calculations: iron mass fraction of Fe₂O₃ (≈ 0.699); Fröhlich condition ε = −2εₘ for a
  Drude metal sphere, ω = ωₚ/√(ε∞ + 2n²), giving ≈ 3.12 eV ≈ 397 nm for silver in glass
  of n = 1.52.
-/

namespace WikiPhysics.NorwichSchoolGlass

axiom arFe : ℝ
axiom ciaaw_iron : (pm 55.845 0.002).mem arFe

def isotopicMean : ℝ :=
  0.05845 * 53.9396090 + 0.91754 * 55.9349363 + 0.02119 * 56.9353928 + 0.00282 * 57.9332744

theorem isotopic_mean_within_error_bar : (pm 55.845 0.002).mem isotopicMean := by
  unfold isotopicMean pm Bar.mem; constructor <;> norm_num

theorem abundances_sum_to_one : (0.05845 : ℝ) + 0.91754 + 0.02119 + 0.00282 = 1 := by norm_num

theorem pure_fe56_excluded : ¬ (pm 55.845 0.002).mem (55.9349363 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨_, h⟩; norm_num at h

theorem round_56_excluded : ¬ (pm 55.845 0.002).mem (56 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨_, h⟩; norm_num at h

theorem rounded_55_85_excluded : ¬ (pm 55.845 0.002).mem (55.85 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨_, h⟩; norm_num at h

/-- Iron mass fraction of Fe₂O₃ with Ar(O) = 15.999, for any Ar(Fe) in the bar. -/
theorem hematite_iron_fraction :
    (0.6993 : ℝ) < 2 * arFe / (2 * arFe + 3 * 15.999) ∧ 2 * arFe / (2 * arFe + 3 * 15.999) < 0.6995 := by
  obtain ⟨h1, h2⟩ := ciaaw_iron
  have hpos : (0 : ℝ) < 2 * arFe + 3 * 15.999 := by linarith
  constructor
  · rw [lt_div_iff₀ hpos]; linarith
  · rw [div_lt_iff₀ hpos]; linarith

/-- Fröhlich resonance: ω² = ωₚ²/(ε∞ + 2n²) with ωₚ = 9.0 eV, ε∞ = 3.7, n = 1.52;
3.11 < ω < 3.13 eV, and hc/ω between 396 and 399 nm. -/
theorem frohlich_peak :
    (3.11 : ℝ) ^ 2 < 9.0 ^ 2 / (3.7 + 2 * 1.52 ^ 2) ∧ (9.0 : ℝ) ^ 2 / (3.7 + 2 * 1.52 ^ 2) < 3.13 ^ 2 ∧
      (396 : ℝ) < 1239.84 / 3.13 ∧ (1239.84 : ℝ) / 3.11 < 399 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

end WikiPhysics.NorwichSchoolGlass
