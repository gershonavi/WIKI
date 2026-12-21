import WikiPhysics.Basic

/-!
# Tiffany glass — opalescence, fracture glass and streamer glass

* Experimental axiom: the standard atomic weight of chromium (a colourant of green glass),
  Ar(Cr) = 51.9961 ± 0.0006 (CIAAW/IUPAC).
* Within (honest note: a consistency check of the IUPAC isotopic abundances and AME masses,
  not an independent measurement): 0.04345·m(⁵⁰Cr) + 0.83789·m(⁵²Cr) + 0.09501·m(⁵³Cr)
  + 0.02365·m(⁵⁴Cr).
* Excluded: pure ⁵²Cr, pure ⁵⁰Cr and the round value 52.
* Calculations: Rayleigh ratio (600/450)⁴ = 256/81 ≈ 3.16 between scattered blue and gold;
  wall thickness m/(4πR²ρ) of a 50 g bubble blown to 15 cm radius (≈ 71 µm, "paper-thin");
  cooling time constant ρcd/(4h) of a 1 mm streamer (12.5 s for h = 50 W/(m²·K)).
-/

namespace WikiPhysics.TiffanyGlass

axiom arCr : ℝ
axiom ciaaw_chromium : (pm 51.9961 0.0006).mem arCr

def isotopicMean : ℝ :=
  0.04345 * 49.9460418 + 0.83789 * 51.9405062 + 0.09501 * 52.9406481 + 0.02365 * 53.9388792

theorem isotopic_mean_within_error_bar : (pm 51.9961 0.0006).mem isotopicMean := by
  unfold isotopicMean pm Bar.mem; constructor <;> norm_num

theorem abundances_sum_to_one : (0.04345 : ℝ) + 0.83789 + 0.09501 + 0.02365 = 1 := by norm_num

theorem pure_cr52_excluded : ¬ (pm 51.9961 0.0006).mem (51.9405062 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨h, _⟩; norm_num at h

theorem pure_cr50_excluded : ¬ (pm 51.9961 0.0006).mem (49.9460418 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨h, _⟩; norm_num at h

theorem round_52_excluded : ¬ (pm 51.9961 0.0006).mem (52 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨_, h⟩; norm_num at h

/-- Rayleigh scattering ∝ λ⁻⁴: blue at 450 nm is scattered 256/81 times more than gold at 600 nm. -/
theorem rayleigh_ratio : ((600 : ℝ) / 450) ^ 4 = 256 / 81 := by norm_num

theorem rayleigh_ratio_bounds : (3.16 : ℝ) < 256 / 81 ∧ (256 / 81 : ℝ) < 3.17 := by
  constructor <;> norm_num

/-- Wall of a 50 g gather blown to R = 0.15 m: t = 0.05/(4π·0.15²·2500) m. With π ∈ (3.14, 3.15)
the thickness in micrometres, 0.05·10⁶/(225π), lies between 70.5 and 70.8 (stated multiplied out). -/
theorem bubble_wall (p : ℝ) (hp : 3.14 < p ∧ p < 3.15) :
    70.5 * (225 * p) < 0.05e6 ∧ (0.05e6 : ℝ) < 70.8 * (225 * p) := by
  obtain ⟨h1, h2⟩ := hp; constructor <;> nlinarith

theorem bubble_area_factor : (4 : ℝ) * 0.15 ^ 2 * 2500 = 225 := by norm_num

/-- Cooling time constant of a 1 mm streamer: 2500·1000·0.001/(4·50) = 12.5 s. -/
theorem streamer_cooling : (2500 : ℝ) * 1000 * 0.001 / (4 * 50) = 12.5 := by norm_num

end WikiPhysics.TiffanyGlass
