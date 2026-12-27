import WikiPhysics.Basic

/-!
# Specific energy (אנרגיה סגולית)

* Circular orbit: from `v² = μ/r` the specific energy is `−μ/(2r)`; ISS and surface values.
* Rotating ring: from `σ = ρ v²` the kinetic energy per mass is `σ/(2ρ)`; steel and carbon fibre.
* Meteoroids: 11.2 and 72 km/s, sum with the gravitational part.
* Chemical: hydrogen, methane, octane, carbon, glucose, stoichiometric H₂/O₂, a Li-ion cell.
* Nuclear: ²³⁵U fission, D–T fusion, and their fractions of `c²` (SI constants from `Basic`).
* Volumetric comparison of liquid hydrogen and gasoline.

**Experimental axiom**: the CODATA enthalpy of formation of liquid water,
285.830 ± 0.040 kJ/mol (published bar, value from memory). `hydrogen_bar` derives from it the higher
heating value of hydrogen, 141.7–141.9 MJ/kg. The other molar enthalpies, densities and strengths are
handbook values from memory, used as plain inputs. Not checked: the range formula of an aircraft.
-/

namespace WikiPhysics.SpecificEnergy

noncomputable section

theorem orbit (μ r v2 : ℝ) (hr : r ≠ 0) (h : v2 = μ / r) : v2 / 2 - μ / r = -μ / (2 * r) := by
  rw [h]; field_simp; ring
theorem iss : |(-3.986e14 : ℝ) / (2 * 6.778e6) + 29.4e6| < 0.01e7 := by
  rw [abs_lt]; constructor <;> norm_num
theorem surface : |(-3.986e14 : ℝ) / 6.371e6 + 62.6e6| < 0.01e7 := by
  rw [abs_lt]; constructor <;> norm_num
theorem climb : (62.6 : ℝ) - 29.4 = 33.2 := by norm_num

theorem ring_limit (σ ρ v : ℝ) (hρ : ρ ≠ 0) (h : σ = ρ * v ^ 2) : v ^ 2 / 2 = σ / (2 * ρ) := by
  rw [h]; field_simp
theorem steel : |(1e9 : ℝ) / (2 * 7850) - 63.7e3| < 100 ∧ |(63.7 : ℝ) / 3.6 - 17.7| < 0.01 := by
  constructor <;> (rw [abs_lt]; constructor <;> norm_num)
theorem carbon_fibre : |(4e9 : ℝ) / (2 * 1800) / 3600 - 309| < 1 := by
  rw [abs_lt]; constructor <;> norm_num

theorem meteor_min : (11.2e3 : ℝ) ^ 2 / 2 = 62.72e6 := by norm_num
theorem meteor_tnt : (14.9 : ℝ) < 62.72 / 4.184 ∧ (62.72 : ℝ) / 4.184 < 15.1 := by constructor <;> norm_num
theorem comet : (72e3 : ℝ) ^ 2 / 2 = 2592e6 := by norm_num
theorem comet_total : (2592 : ℝ) + 63 = 2655 := by norm_num

/-! ## Chemistry: kJ/mol divided by g/mol gives MJ/kg -/

axiom H_water : ℝ
axiom H_water_bar : (pm 285.830 0.040).mem H_water
theorem hydrogen_bar : 141.7 < H_water / 2.016 ∧ H_water / 2.016 < 141.9 := by
  obtain ⟨a, b⟩ := H_water_bar
  norm_num at a b
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num; linarith
  · rw [div_lt_iff₀ (by norm_num)]; norm_num; linarith
theorem hydrogen_lower : |(241.8 : ℝ) / 2.016 - 119.9| < 0.1 := by rw [abs_lt]; constructor <;> norm_num
theorem methane : |(890.4 : ℝ) / 16.04 - 55.5| < 0.1 := by rw [abs_lt]; constructor <;> norm_num
theorem octane : |(5471 : ℝ) / 114.23 - 47.9| < 0.1 := by rw [abs_lt]; constructor <;> norm_num
theorem carbon : |(393.5 : ℝ) / 12.01 - 32.8| < 0.1 := by rw [abs_lt]; constructor <;> norm_num
theorem glucose : |(2803 : ℝ) / 180.16 - 15.6| < 0.1 := by rw [abs_lt]; constructor <;> norm_num
theorem rocket_mix : |(285.8 : ℝ) / 18.015 - 15.9| < 0.1 := by rw [abs_lt]; constructor <;> norm_num
theorem li_ion : |(0.5 : ℝ) * 96485 * 3.7 / 0.1339 / 3600 - 370| < 1 := by
  rw [abs_lt]; constructor <;> norm_num
theorem electric_range : |(0.9e6 : ℝ) * 0.9 / 9.81 * 20 * 0.3 - 495e3| < 1e3 := by
  rw [abs_lt]; constructor <;> norm_num

theorem volumetric : (8.5e3 : ℝ) < 119.9 * 71 + 1 ∧ (119.9 : ℝ) * 71 * 3.7 < 43 * 745 := by
  constructor <;> norm_num

/-! ## Nuclear -/

def fission : ℝ := 202e6 * e * NA / 0.235
def fusion : ℝ := 17.6e6 * e * NA / 0.00503
theorem fission_value : 8.2e13 < fission ∧ fission < 8.4e13 := by
  unfold fission e NA; constructor <;> norm_num
theorem fusion_value : 3.3e14 < fusion ∧ fusion < 3.4e14 := by
  unfold fusion e NA; constructor <;> norm_num
theorem fission_fraction : 0.0009 < fission / c ^ 2 ∧ fission / c ^ 2 < 0.00093 := by
  unfold fission e NA c; constructor <;> norm_num
theorem fusion_fraction : 0.0037 < fusion / c ^ 2 ∧ fusion / c ^ 2 < 0.0038 := by
  unfold fusion e NA c; constructor <;> norm_num

theorem lethal_dose_heating : |(5 : ℝ) / 4186 - 0.0012| < 1e-5 := by rw [abs_lt]; constructor <;> norm_num
theorem vaporisation : |(2257 : ℝ) / 419 - 5.4| < 0.02 := by rw [abs_lt]; constructor <;> norm_num

end

end WikiPhysics.SpecificEnergy
