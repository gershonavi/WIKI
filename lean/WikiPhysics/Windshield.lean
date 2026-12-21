import WikiPhysics.Basic

/-!
# Windshield — laminated glass, reflections, heated coatings and radio shielding

* Experimental axiom: the vacuum magnetic permeability in units of 4π·10⁻⁷ N/A²,
  μ₀/(4π·10⁻⁷) = 1.00000000055 ± 0.00000000015 (CODATA 2018). μ₀ sets the impedance of free
  space Z₀ = μ₀c that governs how a conducting windshield coating shields radio waves.
* Within: Z₀ = 4π·10⁻⁷·r·c lies in 376.73 ± 0.01 Ω for every r in the bar (with π between
  3.141592 and 3.141593 supplied as a hypothesis; Mathlib proves these bounds).
* Excluded: the pre-2019 exact value r = 1, and r = 1.000000001.
* Calculations: mass of a 1.4 m² laminated windshield (2 × 2.1 mm glass + 0.76 mm PVB);
  Brewster angle tan θ_B = 1.52 checked through the s/p Fresnel formulas at 60°; thermal stress in
  a dark frit band 20 K warmer; heating power V²/R of a 10 Ω/sq coating at 12 V and 70 V;
  shielding 1 + Z₀/(2Rₛ) for 6 Ω/sq ≈ 32.4 (≈ 30 dB, about 1 ‰ of the power); 200 mph in m/s.
-/

namespace WikiPhysics.Windshield

axiom mu0Ratio : ℝ
axiom codata2018_mu0 : (pm 1.00000000055 0.00000000015).mem mu0Ratio

/-- Z₀ = 4π·10⁻⁷·r·c is 376.73 ± 0.01 Ω for any r in the CODATA bar. -/
theorem z0_within_error_bar (p r : ℝ) (hp : 3.141592 < p ∧ p < 3.141593)
    (hr : (pm 1.00000000055 0.00000000015).mem r) :
    (pm 376.73 0.01).mem (4 * p * 1e-7 * r * 299792458) := by
  unfold pm Bar.mem at *
  obtain ⟨h1, h2⟩ := hp
  obtain ⟨h3, h4⟩ := hr
  constructor <;> nlinarith [mul_pos (by linarith : (0:ℝ) < p) (by linarith : (0:ℝ) < r)]

theorem old_exact_value_excluded : ¬ (pm 1.00000000055 0.00000000015).mem (1 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨h, _⟩; norm_num at h

theorem too_large_excluded : ¬ (pm 1.00000000055 0.00000000015).mem (1.000000001 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨_, h⟩; norm_num at h

/-- 1.4 m² of glass 2 × 2.1 mm at 2500 kg/m³: 14.7 kg; PVB 0.76 mm at 1070 kg/m³: 1.13848 kg. -/
theorem glass_mass : (1.4 : ℝ) * 0.0042 * 2500 = 14.7 := by norm_num
theorem pvb_mass : (1.4 : ℝ) * 0.00076 * 1070 = 1.13848 := by norm_num

/-- At Brewster's angle the reflected and refracted rays are perpendicular, so
sin θ_t = cos θ_B and tan θ_B = n; for n = 1.52 this needs sin²θ_B = n²/(1+n²). -/
theorem brewster_sin_sq : (1.52 : ℝ) ^ 2 / (1 + 1.52 ^ 2) = 2.3104 / 3.3104 := by norm_num

/-- s-reflectance at 60° (cos i = 0.5, cos t = 0.8218): ((0.5 − 1.52·0.8218)/(0.5 + 1.52·0.8218))²
is 0.183–0.184. -/
theorem rs_60 :
    (0.183 : ℝ) < ((0.5 - 1.52 * 0.8218) / (0.5 + 1.52 * 0.8218)) ^ 2 ∧
    ((0.5 - 1.52 * 0.8218) / (0.5 + 1.52 * 0.8218) : ℝ) ^ 2 < 0.184 := by
  constructor <;> norm_num

/-- Thermal stress of a frit band 20 K warmer: 70 GPa·9·10⁻⁶·20/0.78 ≈ 16.2 MPa. -/
theorem frit_stress :
    (16.1e6 : ℝ) < 70e9 * 9e-6 * 20 / 0.78 ∧ (70e9 * 9e-6 * 20 / 0.78 : ℝ) < 16.2e6 := by
  constructor <;> norm_num

/-- A 10 Ω/sq coating between busbars 1.4 m long and 0.9 m apart: R = 10·0.9/1.4 = 45/7 Ω;
at 12 V this gives 22.4 W, at 70 V 762.2 W. -/
theorem heater_resistance : (10 : ℝ) * 0.9 / 1.4 = 45 / 7 := by norm_num
theorem heater_12V : (12 : ℝ) ^ 2 / (45 / 7) = 22.4 := by norm_num
theorem heater_70V : (762 : ℝ) < 70 ^ 2 / (45 / 7) ∧ (70 ^ 2 / (45 / 7) : ℝ) < 763 := by
  constructor <;> norm_num

/-- Shielding factor 1 + Z₀/(2Rₛ) for Rₛ = 6 Ω/sq: between 32.3 and 32.4, whose square
(the power ratio) exceeds 1000 — i.e. less than 1 ‰ of the power passes. -/
theorem shielding_6 :
    (32.3 : ℝ) < 1 + 376.73 / (2 * 6) ∧ (1 + 376.73 / (2 * 6) : ℝ) < 32.4 := by
  constructor <;> norm_num

theorem shielding_power : (1000 : ℝ) < 32.3 ^ 2 := by norm_num

/-- 200 mph = 200 · 0.44704 m/s = 89.408 m/s. -/
theorem airbag_speed : (200 : ℝ) * 0.44704 = 89.408 := by norm_num

end WikiPhysics.Windshield
