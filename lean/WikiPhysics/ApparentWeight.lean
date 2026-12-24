import WikiPhysics.Basic

/-!
# Apparent weight — elevator, buoyancy, orbit, and the air-buoyancy correction in weighing

* Experimental axiom: density of air-free pure water at 20 °C (Tanaka et al., Metrologia 38, 301,
  2001), ρ = 998.2067 kg/m³; the bar ±0.001 kg/m³ is a rounded version of their uncertainty.
* Propagated: the apparent weight of 1 kg of steel (ρ = 7850 kg/m³) immersed in water,
  m g (1 − ρ_w/ρ_s) with g = 9.80665 m/s², lies in [8.559, 8.560] N. Propagation only.
* Theory (arithmetic): elevator readings m(g ± a); ISS gravity ratio (6371/6791)² ∈ [0.880, 0.881];
  the air-buoyancy difference between weighing 1 kg of water and 1 kg of brass (8000 kg/m³) in air
  of 1.2 kg/m³: 1.2 (1/1000 − 1/8000) kg ≈ 1.05 g.
-/

namespace WikiPhysics.ApparentWeight

def waterDensity : Bar := ⟨998.2067 - 0.001, 998.2067 + 0.001⟩

axiom rhoWater : ℝ
axiom rhoWater_measured : waterDensity.mem rhoWater

theorem steel_in_water (r : ℝ) (hr : waterDensity.mem r) :
    (8.559 : ℝ) ≤ 1 * 9.80665 * (1 - r / 7850) ∧ 1 * 9.80665 * (1 - r / 7850) ≤ (8.560 : ℝ) := by
  obtain ⟨h1, h2⟩ := hr
  have h1' : (998.2067 - 0.001 : ℝ) ≤ r := h1
  have h2' : r ≤ (998.2067 + 0.001 : ℝ) := h2
  constructor <;> nlinarith

/-- Elevator: 70 kg, a = ±1.5 m/s², g = 9.81: readings 791.7 N and 581.7 N; change ±105 N. -/
theorem elevator : (70 : ℝ) * (9.81 + 1.5) = 791.7 ∧ (70 : ℝ) * (9.81 - 1.5) = 581.7 ∧
    (70 : ℝ) * 1.5 = 105 := by norm_num

theorem iss_gravity : (0.880 : ℝ) ≤ (6371 / 6791)^2 ∧ (6371 / 6791 : ℝ)^2 ≤ 0.881 := by
  constructor <;> norm_num

/-- Air buoyancy: 1.2 · (1/1000 − 1/8000) = 0.00105 kg = 1.05 g per kilogram. -/
theorem air_buoyancy : (1.2 : ℝ) * (1 / 1000 - 1 / 8000) = 0.00105 := by norm_num

end WikiPhysics.ApparentWeight
