import WikiPhysics.Basic

/-!
# Outline of physical science — the age of the Earth (physics, chemistry, astronomy, Earth science)

The age of the Earth is a quantity that needed all four main branches of physical science:
radioactivity (physics), isotope chemistry, meteorites (astronomy) and geology.

* Experimental axiom: the radiometric age of the Earth, 4.54 ± 0.05 × 10⁹ years
  (Dalrymple 2001, from Pb isotopes of meteorites and terrestrial lead; ±1 %).
* Within: Patterson's 1956 meteorite Pb–Pb age 4.55 × 10⁹ yr, and the age of the oldest
  solids of the Solar System (calcium–aluminium-rich inclusions), 4.5673 × 10⁹ yr.
* Excluded: Kelvin's conductive-cooling age (1862, about 0.1 × 10⁹ yr), Holmes's first
  U–Pb estimate (1913, 1.6 × 10⁹ yr) and Holmes's 1947 estimate (3.35 × 10⁹ yr).
* Calculation: Kelvin's cooling formula t = (T₀/G)² / (π κ), with T₀ = 3870 K (7000 °F),
  G = 0.0365 K/m (1 °F per 50 ft) and κ = 1.18 × 10⁻⁶ m²/s, gives between 90 and 100 million
  years (1 Myr = 3.15576 × 10¹³ s).
* Calculation: more than one half-life of ²³⁸U (4.468 × 10⁹ yr) has passed since the Earth
  formed, for every age in the bar.
-/

namespace WikiPhysics.OutlineOfPhysicalScience

/-- Age of the Earth in billions of years. -/
axiom ageEarth : ℝ
axiom dalrymple2001 : (pm 4.54 0.05).mem ageEarth

theorem patterson_1956_within_error_bar : (pm 4.54 0.05).mem (4.55 : ℝ) := by
  constructor <;> norm_num

theorem cai_age_within_error_bar : (pm 4.54 0.05).mem (4.5673 : ℝ) := by
  constructor <;> norm_num

theorem kelvin_1862_excluded : ¬ (pm 4.54 0.05).mem (0.1 : ℝ) := by
  rintro ⟨h, _⟩; norm_num at h

theorem holmes_1913_excluded : ¬ (pm 4.54 0.05).mem (1.6 : ℝ) := by
  rintro ⟨h, _⟩; norm_num at h

theorem holmes_1947_excluded : ¬ (pm 4.54 0.05).mem (3.35 : ℝ) := by
  rintro ⟨h, _⟩; norm_num at h

theorem more_than_one_u238_half_life : 1 < ageEarth / 4.468 := by
  obtain ⟨h, _⟩ := dalrymple2001
  change (4.54 : ℝ) - 0.05 ≤ ageEarth at h
  rw [lt_div_iff₀ (by norm_num)]; linarith

/-- (T₀/G)²/κ in seconds; Kelvin's age is this divided by π. -/
noncomputable def kelvinK : ℝ := (3870 / 0.0365) ^ 2 / 1.18e-6

/-- Kelvin's cooling age in millions of years. -/
noncomputable def kelvinAgeMyr : ℝ := kelvinK / Real.pi / 3.15576e13

theorem kelvin_age_window : 90 < kelvinAgeMyr ∧ kelvinAgeMyr < 100 := by
  have hp1 := Real.pi_gt_d2
  have hp2 := Real.pi_lt_d2
  have hpi : 0 < Real.pi := Real.pi_pos
  have hK1 : (9.526e15 : ℝ) < kelvinK := by unfold kelvinK; norm_num
  have hK2 : kelvinK < (9.528e15 : ℝ) := by unfold kelvinK; norm_num
  unfold kelvinAgeMyr
  constructor
  · rw [lt_div_iff₀ (by norm_num), lt_div_iff₀ hpi]; nlinarith
  · rw [div_lt_iff₀ (by norm_num), div_lt_iff₀ hpi]; nlinarith

theorem kelvin_age_excluded_by_radiometry : ¬ (pm 4.54 0.05).mem (kelvinAgeMyr / 1000) := by
  rintro ⟨h, _⟩
  have := kelvin_age_window.2
  change (4.54 : ℝ) - 0.05 ≤ kelvinAgeMyr / 1000 at h
  linarith

end WikiPhysics.OutlineOfPhysicalScience
