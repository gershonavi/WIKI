import WikiPhysics.Basic

/-!
# List of materials properties — the lattice parameter of silicon

* Experimental axiom: the lattice parameter of ideal silicon (22.5 °C, vacuum),
  a = 543.1020511 ± 0.0000089 pm (CODATA 2018); the bar is the stated standard uncertainty.
* Within (consistency window): the cubic cell volume computed from three other material
  properties — the handbook density of natural silicon, 2329.0 ± 0.1 kg/m³, its molar mass
  28.0855 g/mol, and the 8 atoms of the diamond-cubic cell: V = 8M/(ρN_A). The window
  a ± 0.01 pm reflects the 0.1 kg/m³ density uncertainty; it is not the CODATA bar.
* Excluded: a face-centred cubic cell with 4 atoms (V = 4M/(ρN_A)), which would give
  a ≈ 431 pm.
* Worked numbers: thin-rod sound speeds √(E/ρ) for steel and aluminium, the thermal
  expansion of a 1 km steel bridge, and the Dulong–Petit value 3R against copper.
-/

namespace WikiPhysics.ListOfMaterialsProperties

/-- Lattice parameter of silicon, in pm. -/
axiom aSi : ℝ
axiom codata_2018 : (pm 543.1020511 0.0000089).mem aSi

/-- Cell volume from density, in pm³: 8 M / (ρ N_A) × 10³⁶. -/
def cellVolume (atoms : ℚ) : ℚ := atoms * 28.0855e-3 / (2329.0 * 6.02214076e23) * 1e36

/-- The density-derived volume lies between (a − 0.01 pm)³ and (a + 0.01 pm)³ around the
CODATA centre value. -/
theorem density_volume_within_window :
    (543.0920511 : ℚ) ^ 3 < cellVolume 8 ∧ cellVolume 8 < (543.1120511 : ℚ) ^ 3 := by
  unfold cellVolume; constructor <;> norm_num

/-- The CODATA cube lies inside the same window (so the window is centred on the measurement). -/
theorem codata_cube_in_window :
    (543.0920511 : ℚ) ^ 3 < 543.1020511 ^ 3 ∧ (543.1020511 : ℚ) ^ 3 < 543.1120511 ^ 3 := by
  constructor <;> norm_num

/-- An fcc cell with 4 atoms would have half the volume: far below the window. -/
theorem fcc_excluded : cellVolume 4 < (543.0920511 : ℚ) ^ 3 / 1.9 := by
  unfold cellVolume; norm_num

/-- The measured parameter itself lies within 0.01 pm of the centre used above. -/
theorem measured_near_centre : |aSi - 543.1020511| < 0.01 := by
  obtain ⟨h1, h2⟩ := codata_2018
  change (543.1020511 : ℝ) - 0.0000089 ≤ aSi at h1
  change aSi ≤ (543.1020511 : ℝ) + 0.0000089 at h2
  rw [abs_lt]; constructor <;> linarith

/-- Sound in a thin steel rod (E = 200 GPa, ρ = 7850 kg/m³): v² = E/ρ, v between 5040 and 5050 m/s. -/
theorem steel_sound : (5040 : ℚ) ^ 2 < 200e9 / 7850 ∧ (200e9 : ℚ) / 7850 < 5050 ^ 2 := by
  constructor <;> norm_num

/-- Thermal expansion: 1 km of steel (α = 12 × 10⁻⁶ /K) over 40 K grows by 0.48 m. -/
theorem bridge_expansion : (12e-6 : ℚ) * 1000 * 40 = 0.48 := by norm_num

/-- Dulong–Petit: 3R = 24.94 J/(mol·K), within 2.1 % of copper's 24.44 J/(mol·K). -/
theorem dulong_petit_copper : (3 * 8.314462618 - 24.44 : ℚ) / 24.44 < 0.021 := by norm_num

end WikiPhysics.ListOfMaterialsProperties
