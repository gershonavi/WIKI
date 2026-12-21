import WikiPhysics.Basic

/-!
# Corning Inc. — ultra-low expansion, thermal shock, and fibre attenuation

* Experimental axiom: the mean linear thermal expansion of Corning ULE 7972 (titania-silica)
  between 5 and 35 °C, 0 ± 30 ppb/K at 95 % confidence. This is a guaranteed manufacturing
  limit from the product data sheet, not a single measurement — honest but of a different
  kind than a measured bar.
* Within: "about 10⁻⁸ per kelvin" (10 ppb/K), the value usually quoted; and the typical
  within-boule CTE spread of 15 ppb/K.
* Excluded: Corning HPFS 7980 fused silica (520 ppb/K), Pyrex 7740 (3250 ppb/K) and
  soda-lime glass (9000 ppb/K) — none of them would do for the Hubble primary.
* Calculations: length change of a 2.4 m ULE mirror per kelvin, at most 72 nm (< λ/4 of
  632.8 nm); of a 5.08 m Pyrex (Palomar) disc, 16.5 μm; thermal-shock ΔT = σ(1−ν)/(Eα)
  for Pyrex (196 K) and soda-lime (59 K) at σ = 50 MPa; fibre transmission over 1 km at
  17 dB/km (2 %); the distance for 20 dB at 0.17 dB/km (117.6 km); the Rayleigh factor
  (1550/850)⁴ ≈ 11.06.
-/

namespace WikiPhysics.CorningInc

axiom cteULE : ℝ
axiom ule7972_datasheet : (pm 0 30).mem cteULE

theorem usual_quote_within_error_bar : (pm 0 30).mem (10 : ℝ) := by
  constructor <;> norm_num

theorem boule_spread_within_error_bar : (pm 0 30).mem (15 : ℝ) := by
  constructor <;> norm_num

theorem fused_silica_excluded : ¬ (pm 0 30).mem (520 : ℝ) := by
  rintro ⟨_, h⟩; norm_num at h

theorem pyrex_excluded : ¬ (pm 0 30).mem (3250 : ℝ) := by
  rintro ⟨_, h⟩; norm_num at h

theorem soda_lime_excluded : ¬ (pm 0 30).mem (9000 : ℝ) := by
  rintro ⟨_, h⟩; norm_num at h

/-- From the axiom: |ΔL| of a 2.4 m mirror per kelvin is at most 72 nm (ppb × m → nm). -/
theorem hubble_mirror_change : |cteULE * 2.4| ≤ 72 := by
  have ⟨h1, h2⟩ := ule7972_datasheet
  rw [abs_le]; norm_num at h1 h2; constructor <;> nlinarith

theorem quarter_wave_margin : (72 : ℝ) < 632.8 / 4 := by norm_num

theorem palomar_change_um : (3.25e-6 : ℝ) * 5.08 * 1e6 = 16.51 := by norm_num

/-- Thermal-shock temperature difference (K). -/
theorem pyrex_thermal_shock :
    195 < (50e6 : ℝ) * (1 - 0.20) / (62.8e9 * 3.25e-6) ∧ (50e6 : ℝ) * (1 - 0.20) / (62.8e9 * 3.25e-6) < 197 := by
  constructor <;> norm_num

theorem soda_lime_thermal_shock :
    58 < (50e6 : ℝ) * (1 - 0.22) / (73.4e9 * 9e-6) ∧ (50e6 : ℝ) * (1 - 0.22) / (73.4e9 * 9e-6) < 60 := by
  constructor <;> norm_num

/-- 17 dB over 1 km leaves 10^(−1.7) of the power: between 1.99 % and 2.00 %. -/
theorem fiber_1970_one_km : (0.0199 : ℝ) < 10 ^ (-(17 : ℝ) / 10) ∧ (10 : ℝ) ^ (-(17 : ℝ) / 10) < 0.0200 := by
  have e1 : (10 : ℝ) ^ (-(17 : ℝ) / 10) = 1 / (10 : ℝ) ^ ((17 : ℝ) / 10) := by
    rw [show -(17 : ℝ) / 10 = -((17 : ℝ) / 10) by ring, Real.rpow_neg (by norm_num)]; ring
  have e2 : (10 : ℝ) ^ ((17 : ℝ) / 10) = 10 * (10 : ℝ) ^ ((7 : ℝ) / 10) := by
    rw [show (17 : ℝ) / 10 = 1 + 7 / 10 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one]
  -- 10^0.7 lies between 5.0 and 5.03 (5.0119)
  have lo : (5 : ℝ) < (10 : ℝ) ^ ((7 : ℝ) / 10) := by
    have : (5 : ℝ) ^ (10 : ℝ) < (10 : ℝ) ^ (7 : ℝ) := by norm_num
    have h := Real.rpow_lt_rpow (by norm_num) this (show (0 : ℝ) < 1 / 10 by norm_num)
    rwa [← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num), show (10 : ℝ) * (1 / 10) = 1 by norm_num,
      Real.rpow_one, show (7 : ℝ) * (1 / 10) = 7 / 10 by norm_num] at h
  have hi : (10 : ℝ) ^ ((7 : ℝ) / 10) < 5.025 := by
    have : (10 : ℝ) ^ (7 : ℝ) < (5.025 : ℝ) ^ (10 : ℝ) := by norm_num
    have h := Real.rpow_lt_rpow (by positivity) this (show (0 : ℝ) < 1 / 10 by norm_num)
    rwa [← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num), show (10 : ℝ) * (1 / 10) = 1 by norm_num,
      Real.rpow_one, show (7 : ℝ) * (1 / 10) = 7 / 10 by norm_num] at h
  rw [e1, e2]
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

theorem modern_fiber_20dB_distance : (117 : ℝ) < 20 / 0.17 ∧ (20 : ℝ) / 0.17 < 118 := by
  constructor <;> norm_num

theorem rayleigh_factor : (11.05 : ℝ) < (1550 / 850) ^ 4 ∧ ((1550 : ℝ) / 850) ^ 4 < 11.06 := by
  constructor <;> norm_num

end WikiPhysics.CorningInc
