import WikiPhysics.Basic

/-!
# Vycor — leached high-silica glass: pores, water uptake, consolidation and thermal shock

* Experimental axiom: the standard atomic weight of protactinium (Vycor is used to remove
  ²³¹Pa and ²³³Pa in fuel recycling), Ar(Pa) = 231.03588 ± 0.00001 (CIAAW/IUPAC).
* Within (honest note: an identity check — the standard atomic weight of Pa is that of ²³¹Pa,
  so this only compares the CIAAW value with the AME atomic mass of ²³¹Pa).
* Excluded: ²³³Pa (233.04025) and the round value 231.
* Calculations: expansion ratio Vycor/Pyrex (0.75/3.25 < 1/4); volume and linear shrinkage of a
  glass with 28 % pores; specific surface 4φ/(d·ρ_s(1−φ)) of 4 nm pores (≈ 177 m²/g) and pore
  water uptake (≈ 0.177 g/g); Kelvin exponent for 2 nm pores; thermal-shock limit of Vycor;
  photon energy at the 250 nm UV edge.
-/

namespace WikiPhysics.Vycor

axiom arPa : ℝ
axiom ciaaw_protactinium : (pm 231.03588 0.00001).mem arPa

def massPa231 : ℝ := 231.0358825

theorem identity_within_error_bar : (pm 231.03588 0.00001).mem massPa231 := by
  unfold massPa231 pm Bar.mem; constructor <;> norm_num

theorem pa233_excluded : ¬ (pm 231.03588 0.00001).mem (233.0402473 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨_, h⟩; norm_num at h

theorem round_231_excluded : ¬ (pm 231.03588 0.00001).mem (231 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨h, _⟩; norm_num at h

/-- Vycor (0.75·10⁻⁶ /K) expands less than a quarter as much as Pyrex (3.25·10⁻⁶ /K). -/
theorem quarter_of_pyrex : (0.75 : ℝ) / 3.25 < 1 / 4 := by norm_num

/-- Closing 28 % porosity: the remaining volume 0.72 corresponds to a linear factor between
0.895 and 0.897 (checked by cubing), i.e. 10.3–10.5 % linear shrinkage. -/
theorem linear_shrinkage : (0.895 : ℝ) ^ 3 < 0.72 ∧ (0.72 : ℝ) < 0.897 ^ 3 := by
  constructor <;> norm_num

/-- Specific surface of 4 nm cylindrical pores (φ = 0.28, skeleton 2200 kg/m³), in m²/g. -/
theorem specific_surface :
    (176 : ℝ) < 4 * 0.28 / 4e-9 / (2200 * 0.72) / 1000 ∧
    (4 * 0.28 / 4e-9 / (2200 * 0.72) / 1000 : ℝ) < 177 := by
  constructor <;> norm_num

/-- Water held when the pores are full: 0.28/(2.2·0.72) = 0.176–0.177 g per g. -/
theorem water_uptake : (0.176 : ℝ) < 0.28 / (2.2 * 0.72) ∧ (0.28 / (2.2 * 0.72) : ℝ) < 0.177 := by
  constructor <;> norm_num

/-- Kelvin equation for r = 2 nm water pores: 2γV_m/(rRT) lies between 0.52 and 0.53. -/
theorem kelvin_exponent :
    (0.52 : ℝ) < 2 * 0.072 * 18e-6 / (2e-9 * 8.314 * 298) ∧
    (2 * 0.072 * 18e-6 / (2e-9 * 8.314 * 298) : ℝ) < 0.53 := by
  constructor <;> norm_num

/-- …so the pores fill at p/p₀ = e^(−0.523) ≈ 0.59: e^(−0.53) > 1 − 0.53 = 0.47 gives a bound. -/
theorem kelvin_fill_lower : (0.47 : ℝ) ≤ Real.exp (-0.53) := by
  have h := Real.add_one_le_exp (-0.53 : ℝ)
  linarith

/-- Thermal-shock limit 50 MPa·0.81/(66 GPa·0.75·10⁻⁶) between 818 and 819 K. -/
theorem thermal_shock :
    (818 : ℝ) < 50e6 * 0.81 / (66e9 * 0.75e-6) ∧ (50e6 * 0.81 / (66e9 * 0.75e-6) : ℝ) < 819 := by
  constructor <;> norm_num

/-- Photon energy at the 250 nm transmission edge: 1239.84/250 = 4.959 eV. -/
theorem uv_edge : (1239.84 : ℝ) / 250 = 4.95936 := by norm_num

end WikiPhysics.Vycor
