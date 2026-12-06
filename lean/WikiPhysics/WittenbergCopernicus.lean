import WikiPhysics.Basic

/-!
# Wittenberg interpretation of Copernicus — the scale of the heliocentric system

* Experimental axiom: astronomical unit from the 2004 transit of Venus (VT-2004, ESO eso0433):
  149,608,708 ± 11,835 km.
* Theory: the IAU 2012 defined value 149,597,870.7 km — inside.
* Excluded: the Ptolemaic/Copernican solar distance 1142 Earth radii (7.28 × 10⁶ km), Cassini–Richer 1672
  (1.385 × 10⁸ km) and Encke 1835 (1.535 × 10⁸ km).
* Worked numbers: synodic → sidereal periods of Mars and Venus, Copernicus's sidereal year.
-/

namespace WikiPhysics.WittenbergCopernicus

axiom AU : ℝ
axiom AU_measured : (pm 149608708 11835).mem AU

theorem iau_within_error_bar : (pm 149608708 11835).mem 149597870.7 := by
  constructor <;> norm_num

theorem copernican_distance_excluded : ¬ (pm 149608708 11835).mem (1142 * 6378) := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem cassini_excluded : ¬ (pm 149608708 11835).mem 1.385e8 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem encke_excluded : ¬ (pm 149608708 11835).mem 1.535e8 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

/-- 1/T_sid = 1/T_year ∓ 1/T_syn: Mars 687.0 d, Venus 224.70 d. -/
theorem sidereal_periods : (686.9 : ℝ) < 1 / (1 / 365.256 - 1 / 779.94) ∧ 1 / (1 / 365.256 - 1 / 779.94) < (687.1 : ℝ) ∧
    (224.69 : ℝ) < 1 / (1 / 365.256 + 1 / 583.92) ∧ 1 / (1 / 365.256 + 1 / 583.92) < (224.71 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Copernicus: 365 days 15′ 24″ 10‴ (sexagesimal parts of a day) = 365.256713 d, 30 s longer than 365.256363 d. -/
theorem sidereal_year : (365.25671 : ℝ) < 365 + 15 / 60 + 24 / 3600 + 10 / 216000 ∧
    (365 + 15 / 60 + 24 / 3600 + 10 / 216000 : ℝ) < 365.25672 ∧
    (365.256713 - 365.256363) * 86400 < (31 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

end WikiPhysics.WittenbergCopernicus
