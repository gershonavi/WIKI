import WikiPhysics.Basic

/-!
# Fusa Miyake — the decay energy of carbon-14

* Experimental axiom: β⁻ endpoint energy of ¹⁴C, weighted mean of the 1951 (155 ± 1), 1955 (155 ± 1.5) and
  1957 (156 ± 1) keV determinations (TUNL compilation): 155.41 ± 0.64 keV, used at 2σ (±1.28 keV), because the
  mass-difference value lies 1.7σ above the mean — stated in the article.
* Theory: Q = [M(¹⁴C) − M(¹⁴N)]c² with AME2020 atomic masses: 156.476 keV — inside.
* Excluded: subtracting the electron mass a second time from atomic masses (−354.5 keV, no decay).
* Worked numbers: atmospheric ¹⁴C inventory, the 1.2 % spike of 774/775 CE in years of production,
  Libby vs Cambridge half-lives.
-/

namespace WikiPhysics.FusaMiyake

axiom Q : ℝ
axiom Q_measured : (pm 155.41 1.28).mem Q

theorem weighted_mean : (155.40 : ℝ) < (155 * 1 + 155 * (1 / 1.5 ^ 2) + 156 * 1) / (1 + 1 / 1.5 ^ 2 + 1) ∧
    ((155 * 1 + 155 * (1 / 1.5 ^ 2) + 156 * 1) / (1 + 1 / 1.5 ^ 2 + 1) : ℝ) < 155.42 ∧
    (0.639 : ℝ) ^ 2 < 1 / (1 + 1 / 1.5 ^ 2 + 1) ∧ (1 / (1 + 1 / 1.5 ^ 2 + 1) : ℝ) < 0.64 ^ 2 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem mass_difference_within_error_bar :
    (pm 155.41 1.28).mem ((14.0032419884 - 14.00307400425) * 931494.10242) := by
  constructor <;> norm_num

theorem double_electron_excluded :
    ¬ (pm 155.41 1.28).mem ((14.0032419884 - 14.00307400425) * 931494.10242 - 510.99895) := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

/-- 1.2 % of 3.553 × 10²⁸ atmospheric ¹⁴C atoms is 1.56 years of production at 2.74 × 10²⁶ per year. -/
theorem spike_in_years : (1.55 : ℝ) < 0.012 * 3.553e28 / 2.74e26 ∧ (0.012 * 3.553e28 / 2.74e26 : ℝ) < 1.56 := by
  constructor <;> norm_num

/-- Libby (5568 y) vs Cambridge (5730 y): radiocarbon ages scale by 5730/5568 ≈ 1.029. -/
theorem half_life_ratio : (1.029 : ℝ) < 5730 / 5568 ∧ (5730 / 5568 : ℝ) < 1.0292 := by
  constructor <;> norm_num

end WikiPhysics.FusaMiyake
