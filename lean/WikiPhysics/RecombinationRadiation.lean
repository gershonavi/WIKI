import Mathlib

/-!
# Recombination radiation

No experimental axiom: photon energies of free–bound transitions, the recombination
time and the Strömgren radius of an H II region with textbook inputs
(α_B = 2.6e-13 cm³/s, Q = 10^49 s⁻¹, n = 100 cm⁻³).
-/

namespace WikiPhysics.RecombinationRadiation

open Real

/-- Free–bound photon: `hν = E_kin + χ_n`; wavelength `λ[nm] = 1239.84 / hν[eV]`.
Balmer edge (χ₂ = 3.4 eV) ∈ (364.6, 364.7) nm; a 1 eV electron into n = 2 ∈ (281.7, 281.8) nm. -/
theorem balmer_edge : (364.6:ℝ) < 1239.84 / 3.4 ∧ (1239.84:ℝ) / 3.4 < 364.7 := by
  constructor <;> norm_num

theorem balmer_continuum : (281.7:ℝ) < 1239.84 / (1 + 3.4) ∧ (1239.84:ℝ) / (1 + 3.4) < 281.8 := by
  constructor <;> norm_num

/-- Photon energy exceeds the edge for every positive electron energy (continuum above the edge). -/
theorem above_edge (E χ : ℝ) (hE : 0 < E) : χ < E + χ := by linarith

/-- Recombination time `1/(n α)` = 1/(100 · 2.6e-13) s ∈ (3.84, 3.85) × 10^10 s. -/
theorem recomb_time : (3.84e10:ℝ) < 1 / (100 * 2.6e-13) ∧ 1 / (100 * 2.6e-13) < (3.85e10:ℝ) := by
  constructor <;> norm_num

/-- Strömgren: `R³ = 3Q / (4π n² α)` lies between (9.7e18)³ and (9.75e18)³ cm³. -/
theorem stromgren_cube : (9.7e18:ℝ) ^ 3 < 3e49 / (4 * π * 1e4 * 2.6e-13) ∧
    3e49 / (4 * π * 1e4 * 2.6e-13) < (9.75e18:ℝ) ^ 3 := by
  have h1 := Real.pi_gt_d2
  have h2 := Real.pi_lt_d2
  have hp : 0 < 4 * π * 1e4 * 2.6e-13 := by positivity
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

/-- Hence the Strömgren radius `R` (with `R³` as above, `R > 0`) lies in (9.7, 9.75) × 10^18 cm. -/
theorem stromgren_radius (R : ℝ) (hR : 0 < R) (h : R ^ 3 = 3e49 / (4 * π * 1e4 * 2.6e-13)) :
    9.7e18 < R ∧ R < 9.75e18 := by
  obtain ⟨a, b⟩ := stromgren_cube
  constructor
  · exact lt_of_pow_lt_pow_left₀ 3 hR.le (by rw [h]; exact a)
  · exact lt_of_pow_lt_pow_left₀ 3 (by norm_num) (by rw [h] at b; exact b)

end WikiPhysics.RecombinationRadiation
