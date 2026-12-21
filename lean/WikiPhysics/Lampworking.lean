import WikiPhysics.Basic

/-!
# Lampworking — flames, thermal shock, and silver/gold fuming colours

* Experimental axiom: the standard atomic weight of silver, Ar(Ag) = 107.8682 ± 0.0002
  (IUPAC/CIAAW). Silver is the metal "fumed" onto glass for yellow, blue and green effects.
* Within: the isotopic mean of ¹⁰⁷Ag (51.839 %, 106.9050916) and ¹⁰⁹Ag (48.161 %,
  108.9047553), 107.86815. Honest note: a consistency check between two IUPAC tables.
* Excluded: the mean mass number (108), pure ¹⁰⁷Ag, and gold (196.97).
* Calculations: an estimate of the propane–air flame temperature without dissociation
  (2043 kJ/mol over ≈ 954 J/(mol·K) of products → ≈ 2140 K rise); the Drude–Mie resonance
  of small silver and gold particles in glass, ε∞ − (ħω_p/E)² = −2ε_glass, giving E² and the
  wavelength 1240/E (≈ 395 nm and ≈ 515 nm); the thermal-shock ΔT of soda-lime and
  borosilicate glass.
-/

namespace WikiPhysics.Lampworking

axiom arAg : ℝ
axiom ciaaw_silver : (pm 107.8682 0.0002).mem arAg

theorem isotopic_mean_within_error_bar :
    (pm 107.8682 0.0002).mem ((106.9050916 : ℝ) * 0.51839 + 108.9047553 * 0.48161) := by
  unfold pm Bar.mem; constructor <;> norm_num

theorem mass_number_mean_excluded : ¬ (pm 107.8682 0.0002).mem (108 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨_, h⟩; norm_num at h

theorem ag107_excluded : ¬ (pm 107.8682 0.0002).mem (106.9050916 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨h, _⟩; norm_num at h

theorem gold_excluded : ¬ (pm 107.8682 0.0002).mem (196.966570 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨_, h⟩; norm_num at h

/-- Products of C₃H₈ + 5 O₂ + 18.8 N₂: 3 CO₂ (54), 4 H₂O (43), 18.8 N₂ (33) J/(mol·K). -/
theorem flame_temperature_estimate :
    (3 : ℝ) * 54 + 4 * 43 + 18.8 * 33 = 954.4 ∧
      (2140 : ℝ) < 2043e3 / 954.4 ∧ (2043e3 : ℝ) / 954.4 < 2141 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- Silver: 3.7 − 81/E² = −4.5 ⇒ E² = 81/8.2; λ = 1240/E between 394 and 395 nm,
checked as 1240²/E² bounds. -/
theorem silver_resonance :
    (394 : ℝ) ^ 2 < 1240 ^ 2 / (81 / (3.7 + 2 * 2.25)) ∧
      (1240 : ℝ) ^ 2 / (81 / (3.7 + 2 * 2.25)) < 395 ^ 2 := by
  constructor <;> norm_num

/-- Gold (Drude part only): ε∞ = 9.5 ⇒ λ between 515 and 516 nm. -/
theorem gold_resonance :
    (515 : ℝ) ^ 2 < 1240 ^ 2 / (81 / (9.5 + 2 * 2.25)) ∧
      (1240 : ℝ) ^ 2 / (81 / (9.5 + 2 * 2.25)) < 516 ^ 2 := by
  constructor <;> norm_num

theorem thermal_shock :
    (61 : ℝ) < 50e6 * (1 - 0.22) / (70e9 * 9.0e-6) ∧ (50e6 : ℝ) * (1 - 0.22) / (70e9 * 9.0e-6) < 62 ∧
      (189 : ℝ) < 50e6 * (1 - 0.20) / (64e9 * 3.3e-6) ∧ (50e6 : ℝ) * (1 - 0.20) / (64e9 * 3.3e-6) < 190 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

end WikiPhysics.Lampworking
