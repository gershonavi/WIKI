import WikiPhysics.Basic

/-!
# Glass-ceramic-to-metal seals — matching expansion, nucleating crystals

* Experimental axiom: the standard atomic weight of molybdenum, Ar(Mo) = 95.95 ± 0.01
  (IUPAC/CIAAW 2013). Molybdenum is one of the low-expansion metals named in the article.
* Within: the isotopic mean of the seven stable Mo isotopes (atomic masses from the atomic
  mass evaluation, abundances 14.649, 9.187, 15.873, 16.673, 9.582, 24.292, 9.744 %), 95.9488.
  Honest note: a consistency check between two IUPAC tables, not an independent measurement.
* Excluded: the plain mean of the mass numbers (96), the mass of the most abundant isotope
  ⁹⁸Mo (97.905), and tungsten (183.84).
* Calculations: critical nucleus radius r* = 2γ/ΔG_v; crystal fraction needed to hit a target
  expansion (linear mixing); residual stress in a seal with a 0.5 ppm/K mismatch; time for a
  helium leak to raise the pressure in a small package by 1 mbar.
-/

namespace WikiPhysics.GlassCeramicMetalSeal

axiom arMo : ℝ
axiom ciaaw_molybdenum : (pm 95.95 0.01).mem arMo

theorem isotopic_mean_within_error_bar :
    (pm 95.95 0.01).mem
      (((91.906807 : ℝ) * 14.649 + 93.905084 * 9.187 + 94.905838 * 15.873 + 95.904676 * 16.673 +
        96.906018 * 9.582 + 97.905404 * 24.292 + 99.907471 * 9.744) / 100) := by
  unfold pm Bar.mem; constructor <;> norm_num

theorem abundances_sum : (14.649 : ℝ) + 9.187 + 15.873 + 16.673 + 9.582 + 24.292 + 9.744 = 100 := by
  norm_num

theorem mass_number_mean_excluded :
    ¬ (pm 95.95 0.01).mem (((92 : ℝ) + 94 + 95 + 96 + 97 + 98 + 100) / 7) := by
  unfold pm Bar.mem; rintro ⟨_, h⟩; norm_num at h

theorem mo98_excluded : ¬ (pm 95.95 0.01).mem (97.905404 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨_, h⟩; norm_num at h

theorem tungsten_excluded : ¬ (pm 95.95 0.01).mem (183.84 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨_, h⟩; norm_num at h

/-- r* = 2γ/ΔG_v, γ = 0.1 J/m², ΔG_v = ΔH_v ΔT / T_m = 0.95e9 · 300 / 1306 J/m³. -/
theorem critical_nucleus :
    (0.91e-9 : ℝ) < 2 * 0.1 / (0.95e9 * 300 / 1306) ∧
      (2 : ℝ) * 0.1 / (0.95e9 * 300 / 1306) < 0.92e-9 := by
  constructor <;> norm_num

/-- Crystal fraction f with f·13 + (1 − f)·7 = 11 (ppm/K). -/
theorem crystal_fraction : ((11 : ℝ) - 7) / (13 - 7) = 2 / 3 ∧
    (2 / 3 : ℝ) * 13 + (1 - 2 / 3) * 7 = 11 := by
  constructor <;> norm_num

/-- σ = E Δα ΔT / (1 − ν), E = 70 GPa, Δα = 0.5 ppm/K, ΔT = 500 K, ν = 0.22. -/
theorem seal_stress :
    (22.4e6 : ℝ) < 70e9 * 0.5e-6 * 500 / (1 - 0.22) ∧
      (70e9 : ℝ) * 0.5e-6 * 500 / (1 - 0.22) < 22.5e6 := by
  constructor <;> norm_num

/-- Leak of 1e-9 mbar·L/s into 1e-3 L: seconds to gain 1 mbar, and that in days. -/
theorem leak_time : (1 : ℝ) / (1e-9 / 1e-3) = 1e6 ∧
    (11.5 : ℝ) < 1e6 / 86400 ∧ (1e6 : ℝ) / 86400 < 11.6 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

end WikiPhysics.GlassCeramicMetalSeal
