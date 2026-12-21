import WikiPhysics.Basic

/-!
# Pyrex — thermal shock, composition, viscosity, and the Palomar mirror blank

* Experimental axiom: the certified viscosity of NIST SRM 717a (high-boron glass supplied by
  Corning) at 932 °C, log₁₀(η / Pa·s) = 4.00 ± 0.16.
* Within (honest note: the certificate's own Fulcher fit, A = −2.5602, B = 4852.2,
  T₀ = 192.462 °C, evaluated at 932 °C; a consistency check, not an independent measurement):
  4.0009.
* Excluded: log η = 3.00 (the certified value at 1065 °C), 6.6 (softening-point viscosity)
  and 12 (annealing-point viscosity).
* Calculations: thermal-shock ΔT = σ(1 − ν)/(Eα) at σ = 50 MPa for soda-lime (≈ 61.9 K) and
  borosilicate (≈ 192.3 K) glass and their ratio (≈ 3.1); oxygen mass fraction of Corning 7740
  from its oxide analysis (≈ 54.0 %); cooling rate 8κΔT/L² of a 0.6 m blank with ΔT = 1 K and
  the time for 500 K (≈ 1.06 years).
-/

namespace WikiPhysics.Pyrex

axiom logEta932 : ℝ
axiom nist_srm717a_932 : (pm 4.00 0.16).mem logEta932

theorem fulcher_within_error_bar :
    (pm 4.00 0.16).mem ((-2.5602 : ℝ) + 4852.2 / (932 - 192.462)) := by
  unfold pm Bar.mem; constructor <;> norm_num

theorem value_at_1065_excluded : ¬ (pm 4.00 0.16).mem (3.00 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨h, _⟩; norm_num at h

theorem softening_excluded : ¬ (pm 4.00 0.16).mem (6.6 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨_, h⟩; norm_num at h

theorem annealing_excluded : ¬ (pm 4.00 0.16).mem (12 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨_, h⟩; norm_num at h

/-- Thermal-shock temperature differences at 50 MPa and their ratio. -/
theorem thermal_shock :
    (61.9 : ℝ) < 50e6 * (1 - 0.22) / (70e9 * 9e-6) ∧ (50e6 : ℝ) * (1 - 0.22) / (70e9 * 9e-6) < 62 ∧
      (192.3 : ℝ) < 50e6 * (1 - 0.20) / (64e9 * 3.25e-6) ∧ (50e6 : ℝ) * (1 - 0.20) / (64e9 * 3.25e-6) < 192.4 ∧
      (3.1 : ℝ) < (70e9 * 9e-6 / (1 - 0.22)) / (64e9 * 3.25e-6 / (1 - 0.20)) ∧
      (70e9 * 9e-6 / (1 - 0.22) : ℝ) / (64e9 * 3.25e-6 / (1 - 0.20)) < 3.11 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Oxygen in Corning 7740 from 80.6 % SiO₂, 13.0 % B₂O₃, 4.0 % Na₂O, 2.3 % Al₂O₃: ≈ 54.0 %. -/
theorem oxygen_fraction :
    (53.99 : ℝ) < 80.6 * 31.998 / 60.083 + 13 * 47.997 / 69.62 + 4 * 15.999 / 61.979 + 2.3 * 47.997 / 101.96 ∧
      (80.6 : ℝ) * 31.998 / 60.083 + 13 * 47.997 / 69.62 + 4 * 15.999 / 61.979 + 2.3 * 47.997 / 101.96 < 54.01 := by
  constructor <;> norm_num

/-- Cooling a 0.6 m slab at 8κΔT/L² with κ = 1.13/(2230·750) and ΔT = 1 K: 500 K take 1.05–1.07 years. -/
theorem palomar_cooling :
    (1.05 : ℝ) < 500 / (8 * (1.13 / (2230 * 750)) * 1 / 0.6 ^ 2 * 86400 * 365) ∧
      (500 : ℝ) / (8 * (1.13 / (2230 * 750)) * 1 / 0.6 ^ 2 * 86400 * 365) < 1.07 := by
  constructor <;> norm_num

end WikiPhysics.Pyrex
