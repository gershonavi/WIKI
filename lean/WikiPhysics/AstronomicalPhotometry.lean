import WikiPhysics.Basic

/-!
# Photometry (astronomy) (פוטומטריה (אסטרונומיה))

Exact statements:
* `distance_free`: a colour index does not depend on the distance; `extinction_line`: two measurements give the
  magnitude above the atmosphere; `surface_brightness`: flux per solid angle does not depend on distance.

Experiment (one axiom):
* `T_51Peg` with `T_51Peg_bar`: effective temperature of 51 Pegasi, 5768 ± 8 K (value quoted in the English Wikipedia
  article; the bar is the one given there, a formal fitting error).
* `blackbody_outside_error_bar`: Ballesteros' black-body formula with `B-V = 0.70` gives 5602 K, which is excluded;
  `blackbody_three_percent`: it is still right to 3 %.

Worked numbers: magnitude steps, transit depths, photon noise, reddening. The colours of the other stars in the
article's table are rounded values from memory.
* `pair_of_stars` (tenth powers), `giant_radius`, `snr`, `exposure`, `transit_time`: worked numbers. The zero point (1000 photons per cm² s Å) is a rounded value from memory.
* `distance_error`: 10^{0.02} between 1.047 and 1.048 (fiftieth powers), 10^{0.05} between 1.122 and 1.123 (twentieth powers).
-/

namespace WikiPhysics.AstronomicalPhotometry

noncomputable section

open Real

/-- `2.512⁵` is 100 to a part in ten thousand -/
theorem pogson : (99.9 : ℝ) < 2.512 ^ 5 ∧ (2.512 ^ 5 : ℝ) < (100.1 : ℝ) := by norm_num

theorem distance_free (B V μ : ℝ) : (B + μ) - (V + μ) = B - V := by ring

theorem extinction_line (m₀ k : ℝ) : 2 * (m₀ + k * 1) - (m₀ + k * 2) = m₀ := by ring

theorem extinction_example : (2 * 10.25 - 10.50 : ℝ) = 10.00 := by norm_num

theorem surface_brightness (L A d : ℝ) (hd : d ≠ 0) (hA : A ≠ 0) :
    (L / (4 * π * d ^ 2)) / (A / d ^ 2) = L / (4 * π * A) := by
  have := Real.pi_ne_zero
  field_simp

axiom T_51Peg : ℝ
axiom T_51Peg_bar : (pm 5768 8).mem T_51Peg

/-- Ballesteros' formula -/
def Tcol (c : ℝ) : ℝ := 4600 * (1 / (0.92 * c + 1.7) + 1 / (0.92 * c + 0.62))

theorem Tcol_value : (5601 : ℝ) < Tcol 0.70 ∧ Tcol 0.70 < (5602 : ℝ) := by
  unfold Tcol
  constructor <;> norm_num

theorem colour_51Peg : (6.16 - 5.46 : ℝ) = 0.70 := by norm_num

theorem blackbody_outside_error_bar : Tcol 0.70 < T_51Peg := by
  have h : (5768 - 8 : ℝ) ≤ T_51Peg := T_51Peg_bar.1
  linarith [Tcol_value.2]

theorem blackbody_three_percent : T_51Peg < 1.032 * Tcol 0.70 := by
  have h : T_51Peg ≤ (5768 + 8 : ℝ) := T_51Peg_bar.2
  linarith [Tcol_value.1]

theorem transits : (0.0100 : ℝ) < (69911 / 695700) ^ 2 ∧ ((69911 / 695700) ^ 2 : ℝ) < (0.0102 : ℝ) ∧
    (8.3e-5 : ℝ) < (6371 / 695700) ^ 2 ∧ ((6371 / 695700) ^ 2 : ℝ) < (8.4e-5 : ℝ) := by norm_num

theorem photon_noise : (244 : ℝ) < √60000 ∧ √60000 < (245 : ℝ) ∧ (60000 - 100 * 100 : ℝ) = 50000 := by
  refine ⟨?_, ?_, by norm_num⟩
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem reddening : (3.1 * 0.3 : ℝ) = 0.93 := by norm_num

theorem pair_of_stars : (10 : ℝ) ^ 3 < 2 ^ 10 ∧ (2 : ℝ) ^ 100 < 10 ^ 31 ∧ (2.5 * 0.3 : ℝ) = 0.75 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num
theorem giant_radius : |(10 * (5772 / 4000) ^ 2 : ℝ) - 20.8| < 0.1 := by rw [abs_lt]; constructor <;> norm_num
theorem snr : (50000 + 100 * (100 + 5 ^ 2) : ℝ) = 250 ^ 2 ∧ (50000 / 250 : ℝ) = 200 := by constructor <;> norm_num
theorem exposure : |(7850 * 880 * 1000 * 1e-8 * 0.3 : ℝ) - 20.7| < 0.1 := by rw [abs_lt]; constructor <;> norm_num
theorem transit_time : |(1391400 / 29.8 / 3600 : ℝ) - 13| < 0.1 := by rw [abs_lt]; constructor <;> norm_num

theorem distance_error : (1.047 : ℝ) ^ 50 < 10 ∧ (10 : ℝ) < 1.048 ^ 50 ∧ (1.122 : ℝ) ^ 20 < 10 ∧ (10 : ℝ) < 1.123 ^ 20 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

end

end WikiPhysics.AstronomicalPhotometry
