import WikiPhysics.Basic

/-!
# עידן האטום (Atomic Age): the numbers behind the promises

Energy per kilogram of U-235, its TNT equivalent, the "vitamin pill" claim, the fraction of
mass converted, chain-reaction growth, and the Megatons-to-Megawatts arithmetic.
-/

namespace WikiPhysics.AtomicAge
open WikiPhysics

/-- Energy per kilogram of U-235 if every nucleus fissions, with 200 MeV per fission and molar
mass 0.235 kg/mol: about 8.2 × 10¹³ J/kg. -/
noncomputable def E_per_kg : ℝ := 200e6 * e * NA / 0.235

theorem energy_per_kg : 8.1e13 < E_per_kg ∧ E_per_kg < 8.3e13 := by
  unfold E_per_kg e NA
  constructor <;> norm_num

/-- In tonnes of TNT (1 kt = 4.184 × 10¹² J): one kilogram is about 20 kilotons. -/
theorem kilotons_per_kg : 19 < E_per_kg / 4.184e12 ∧ E_per_kg / 4.184e12 < 20 := by
  unfold E_per_kg e NA
  constructor <;> norm_num

/-- David Dietz's "pellet the size of a vitamin pill": a year of driving, 1000 L of petrol at
34.2 MJ/L = 3.42 × 10¹⁰ J, needs about 0.42 g of U-235 — if it could be fissioned completely. -/
theorem vitamin_pill : 0.40e-3 < 3.42e10 / E_per_kg ∧ 3.42e10 / E_per_kg < 0.43e-3 := by
  unfold E_per_kg e NA
  constructor <;> norm_num

/-- Fraction of the rest mass converted: 200 MeV out of 235 × 931.494 MeV, about 0.09 %. -/
theorem mass_fraction : 0.00090 < (200 : ℝ) / (235 * 931.494) ∧ (200 : ℝ) / (235 * 931.494) < 0.00092 := by
  constructor <;> norm_num

/-- Doubling each generation (k = 2), 80 generations give about 1.2 × 10²⁴ fissions —
the number of nuclei in roughly half a kilogram of U-235. -/
theorem eighty_generations : (1e24 : ℝ) < 2 ^ 80 ∧ (2 : ℝ) ^ 80 < 2e24 := by
  constructor <;> norm_num

/-- Megatons to Megawatts: 500 t of highly enriched uranium from 20 000 warheads is 25 kg per
warhead. -/
theorem megatons_to_megawatts : (500000 : ℝ) / 20000 = 25 := by norm_num

/-- Dyson's Orion ark at 3.3 % of light speed reaches Alpha Centauri (4.37 light-years) in
about 132 years. -/
theorem orion_trip : 132 < (4.37 : ℝ) / 0.033 ∧ (4.37 : ℝ) / 0.033 < 133 := by
  constructor <;> norm_num

end WikiPhysics.AtomicAge
