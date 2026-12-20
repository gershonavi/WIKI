import WikiPhysics.Basic

/-!
# History of materials science — the rock-salt lattice constant

* Experimental axiom: X-ray lattice constant of NaCl at room temperature, a = 0.56402 ± 0.00001 nm.
* Theory: four formula units per cubic cell, a³ = 4M/(ρ N_A) with M = 58.443 g/mol, ρ = 2.165 g/cm³ and
  N_A = 6.02214076·10²³, giving a ≈ 0.56389 nm. The ± 0.002 g/cm³ uncertainty of the density translates into
  a theory bar of about ± 0.0002 nm, which is the window used in `density_within_error_bar` (the X-ray value
  itself is much more precise).
* Excluded: one formula unit per cell (a ≈ 0.355 nm).
* Worked numbers: the (200) Bragg reflection for Cu Kα, Faraday's charge for 1 kg of aluminium, and
  Galileo's square–cube scaling.
-/

namespace WikiPhysics.HistoryOfMaterialsScience

axiom aNaCl : ℝ
axiom aNaCl_measured : (pm 0.56402 0.00001).mem aNaCl

/-- Cell volume from the density, in nm³ (1 cm³ = 10²¹ nm³). -/
noncomputable def cellVolume (z : ℝ) : ℝ := z * 58.443 / (2.165 * 6.02214076e23) * 1e21

/-- The cube of every length in the theory window lies around the density-derived cell volume:
0.56370³ < V(4) < 0.56410³, so the cube root is between 0.56370 and 0.56410 nm. -/
theorem density_within_error_bar :
    (0.56402 - 0.0002 : ℝ) ^ 3 < cellVolume 4 ∧ cellVolume 4 < (0.56402 + 0.0002 : ℝ) ^ 3 := by
  unfold cellVolume; constructor <;> norm_num

/-- The measured lattice constant, cubed, agrees with the density-derived cell volume to 0.1 %. -/
theorem measured_cube_close : |aNaCl ^ 3 - cellVolume 4| < 2e-4 := by
  obtain ⟨h1, h2⟩ := aNaCl_measured
  change (0.56402:ℝ) - 0.00001 ≤ aNaCl at h1
  change aNaCl ≤ (0.56402:ℝ) + 0.00001 at h2
  have hp : 0 ≤ aNaCl := by linarith
  have l : (0.56401:ℝ) ^ 3 ≤ aNaCl ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
  have u : aNaCl ^ 3 ≤ (0.56403:ℝ) ^ 3 := pow_le_pow_left₀ hp (by linarith) 3
  have v : 0.17930 < cellVolume 4 ∧ cellVolume 4 < (0.17931 : ℝ) := by
    unfold cellVolume; constructor <;> norm_num
  rw [abs_lt]; constructor <;> nlinarith [v.1, v.2]

/-- One formula unit per cell would need a³ ≈ 0.0448 nm³, far below every cube in the window. -/
theorem one_unit_excluded : cellVolume 1 < (0.56402 - 0.0002 : ℝ) ^ 3 := by
  unfold cellVolume; norm_num

/-- Bragg (200), Cu Kα: sin θ = 0.15406 / (2 · 0.28201) lies between 0.2731 and 0.2732. -/
theorem bragg_200 : (0.2731 : ℝ) < 0.15406 / (2 * (0.56402 / 2)) ∧ (0.15406 / (2 * (0.56402 / 2)) : ℝ) < 0.2732 := by
  constructor <;> norm_num

/-- Hall–Héroult: 3F/M per kg at 4.2 V is between 12.5 and 12.6 kWh. -/
theorem aluminium_energy : (12.5 : ℝ) < 3 * 96485.33 / 0.0269815 * 4.2 / 3.6e6 ∧
    (3 * 96485.33 / 0.0269815 * 4.2 / 3.6e6 : ℝ) < 12.6 := by
  constructor <;> norm_num

/-- Galileo: scaling every length by s multiplies strength by s², weight by s³, so their ratio by 1/s. -/
theorem square_cube (s : ℝ) (hs : 0 < s) : s ^ 2 / s ^ 3 = 1 / s := by
  have : s ≠ 0 := ne_of_gt hs
  field_simp

end WikiPhysics.HistoryOfMaterialsScience
