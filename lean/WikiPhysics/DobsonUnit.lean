import WikiPhysics.Basic

/-!
# Dobson unit (יחידת דובסון)

`DU = 1e-5 m · p₀/(k_B T₀)` with `p₀ = 101325 Pa`, `T₀ = 273.15 K` and the exact SI value of `k_B`.

* `unit_value`: 2.6867e20 < DU < 2.6869e20 molecules per m²; `unit_mol`, `unit_mass`: 0.446 mmol/m² and 21.4 mg/m² for ozone;
* `triangle`: the triangular profile gives 297.7 DU; `world_ozone`: total mass; `fraction`: one molecule in 2.7 million;
* `pair_method`: subtracting two pairs removes any common term; `inversion`: the worked measurement;
* `transmission`: the light passing 300 units is the cube of that passing 100 units; `ratio_value`: the factor 2.4.

No experimental axiom: the unit is a definition. The absorption coefficients 1.388 and 1.882 per cm are quoted from the NOAA handbook page
on Dobson absorption coefficients and enter only as worked numbers.
* `surface_ozone`, `langley_line`, `slant_path` (squares), `catalysis` (the two steps add up to O + O₃ → 2 O₂, atom counts), `bond_wavelength`.
* The exponent 1.2 of the rule of thumb and the bond energy 498 kJ/mol are rounded values from memory.
-/

namespace WikiPhysics.DobsonUnit

noncomputable section

/-- molecules per m² -/
def DU : ℝ := 1e-5 * (101325 / (kB * 273.15))

theorem unit_value : (2.6867e20 : ℝ) < DU ∧ DU < (2.6869e20 : ℝ) := by
  unfold DU kB
  constructor <;> norm_num

theorem unit_mol : (4.461e-4 : ℝ) < DU / NA ∧ DU / NA < (4.462e-4 : ℝ) := by
  unfold DU kB NA
  constructor <;> norm_num

/-- g per m²: ozone 48.0 g/mol, sulfur dioxide 64.07 g/mol -/
theorem unit_mass : (0.0214 : ℝ) < DU / NA * 48.0 ∧ DU / NA * 48.0 < (0.0215 : ℝ) ∧
    (0.0285 : ℝ) < DU / NA * 64.07 ∧ DU / NA * 64.07 < (0.0287 : ℝ) := by
  unfold DU kB NA
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem triangle : (297 : ℝ) < 1 / 2 * 32000 * 5e18 / DU ∧ 1 / 2 * 32000 * 5e18 / DU < (298 : ℝ) := by
  unfold DU kB
  constructor <;> norm_num

/-- kg of ozone for 300 DU over 5.1e14 m² -/
theorem world_ozone : (3.2e12 : ℝ) < 300 * 0.0214e-3 * 5.1e14 ∧ (300 : ℝ) * 0.0215e-3 * 5.1e14 < 3.3e12 := by
  constructor <;> norm_num

theorem fraction : (8000 : ℝ) / 0.003 > 2.6e6 ∧ (8000 : ℝ) / 0.003 < 2.7e6 := by constructor <;> norm_num

/-- `h` is the haze term common to the two pairs -/
theorem pair_method (a d X m h : ℝ) : (a * X * m + h) - (d * X * m + h) = (a - d) * X * m := by ring

theorem inversion : (0.300 : ℝ) < 0.625 / (1.388 * 1.5) ∧ (0.625 : ℝ) / (1.388 * 1.5) < 0.301 := by constructor <;> norm_num

/-- transmissions `T` with `T = 10^(-0.5646)` (300 DU) and `T = 10^(-0.1882)` (100 DU): since `0.5646 = 3 · 0.1882`,
the first is the cube of the second (stated with tenth powers) -/
theorem transmission (T : ℝ) (h0 : 0 < T) (h : T ^ 10 = 10 ^ (-1.882 : ℝ)) : (T ^ 3) ^ 10 = 10 ^ (-5.646 : ℝ) := by
  have e : (T ^ 3) ^ 10 = (T ^ 10) ^ 3 := by ring
  rw [e, h, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

theorem ratio_value : (2.3 : ℝ) < 0.648 / 0.272 ∧ (0.648 : ℝ) / 0.272 < 2.4 := by constructor <;> norm_num

theorem surface_ozone : |(50e-9 * 2.5e25 * 1500 / 2.687e20 : ℝ) - 7| < 0.1 := by rw [abs_lt]; constructor <;> norm_num
theorem langley_line : |((0.875 - 0.250) / 1.5 / 1.388 : ℝ) - 0.300| < 0.001 ∧ (0.875 + (0.875 - 0.250) / 1.5 * 1.5 : ℝ) = 1.5 := by
  constructor
  · rw [abs_lt]; constructor <;> norm_num
  · norm_num
theorem slant_path : (5.2 : ℝ) ^ 2 < 1 / (1 - (6371 / 6393 * 0.98481) ^ 2) ∧
    1 / (1 - (6371 / 6393 * 0.98481) ^ 2) < (5.22 : ℝ) ^ 2 := by constructor <;> norm_num
/-- (Cl, O₃, ClO, O₂, O) changes of the two steps -/
theorem catalysis : (![-1, -1, 1, 1, 0] : Fin 5 → ℤ) + ![1, 0, -1, 1, -1] = ![0, -1, 0, 2, -1] := by decide
theorem bond_wavelength : |(6.62607e-34 * 2.99792e8 * 6.02214e23 / 498e3 * 1e9 : ℝ) - 240.2| < 0.1 := by
  rw [abs_lt]; constructor <;> norm_num

end

end WikiPhysics.DobsonUnit
