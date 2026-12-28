import WikiPhysics.Basic

/-!
# Sterile neutrino (נייטרינו סטרילי)

**Experimental axioms** (published one-sigma bars)
* number of active species from the Z width, `2.9963 ± 0.0074` (LEP data with the 2020 luminosity correction);
* effective number of species from the microwave background, `2.99 ± 0.17` (Planck 2018 with BAO).

Theory: three active species lie inside both bars; a fourth active one is excluded by the first, and a fully
thermalised sterile one (4.044) by the second. The second exclusion does not apply to a sterile state that never
reached equilibrium.
Also: LSND phases, the appearance–disappearance relation, the seesaw eigenvalues, the decay photon.
* `invisible_width`: 2495.2 − 1744.4 − 3·83.98 over 167.2 (rounded LEP widths, from memory); `oscillation_length`; `seesaw_exact`, `seesaw_small`;
* `tremaine_gunn`: the phase-space bound for the rounded halo numbers; `one_species`: 7/8·(4/11)^{4/3}, cubed.
* `earth_resonance`: 1 eV² over 2·10⁻¹³ eV (rounded matter potential).
-/

namespace WikiPhysics.SterileNeutrino

open Real

noncomputable section

axiom Nz : ℝ
axiom Nz_bar : (pm 2.9963 0.0074).mem Nz
axiom Neff : ℝ
axiom Neff_bar : (pm 2.99 0.17).mem Neff

theorem three_active_within_error_bar : (pm 2.9963 0.0074).mem 3 := by
  constructor
  · show (2.9963 : ℝ) - 0.0074 ≤ 3
    norm_num
  · show (3 : ℝ) ≤ 2.9963 + 0.0074
    norm_num
theorem fourth_active_excluded : Nz + 100 * 0.0074 < 4 := by
  have h : Nz ≤ (2.9963 : ℝ) + 0.0074 := Nz_bar.2
  norm_num at h ⊢; linarith
theorem cosmology_within_error_bar : (pm 2.99 0.17).mem 3.044 := by
  constructor
  · show (2.99 : ℝ) - 0.17 ≤ 3.044
    norm_num
  · show (3.044 : ℝ) ≤ 2.99 + 0.17
    norm_num
/-- a thermalised sterile state is more than five further bars away -/
theorem thermal_sterile_outside : Neff + 5 * 0.17 < 4.044 := by
  have h : Neff ≤ (2.99 : ℝ) + 0.17 := Neff_bar.2
  norm_num at h ⊢; linarith

/-! ## Oscillations -/

theorem lsnd_phase : |1.267 * (2.5e-3 : ℝ) * (30 / 40) - 0.0024| < 0.0001 ∧
    |1.267 * (1 : ℝ) * (30 / 40) - 0.95| < 0.001 := by
  constructor <;> rw [abs_lt] <;> constructor <;> norm_num
/-- the known splittings give nothing at LSND: `sin² x ≤ x²` -/
theorem known_splitting_negligible : Real.sin 0.0024 ^ 2 ≤ 5.8e-6 := by
  have h := Real.sin_le (x := 0.0024) (by norm_num)
  have h0 := Real.sin_nonneg_of_nonneg_of_le_pi (x := 0.0024) (by norm_num) (by linarith [Real.pi_gt_three])
  have : Real.sin 0.0024 ^ 2 ≤ 0.0024 ^ 2 := pow_le_pow_left₀ h0 h 2
  have h2 : (0.0024 : ℝ) ^ 2 ≤ 5.8e-6 := by norm_num
  linarith
/-- appearance = ¼ × product of the leading-order disappearances -/
theorem appearance_disappearance (ue um : ℝ) : 4 * ue * um = 1 / 4 * (4 * ue) * (4 * um) := by ring
theorem required_muon : 4 * (0.004 : ℝ) / 0.1 = 0.16 := by norm_num

/-! ## Seesaw -/

/-- both eigenvalues satisfy `x² − M x − m² = 0`; their product is `−m²` -/
theorem seesaw_product (M m x y : ℝ) (hx : x ^ 2 - M * x - m ^ 2 = 0) (hs : x + y = M) : x * y = -m ^ 2 := by
  have : y = M - x := by linarith
  rw [this]; linear_combination -hx
/-- the light one is at most `m²/M` in size -/
theorem light_mass (M m y : ℝ) (hM : 0 < M) (hy : 0 < y) (h : y ^ 2 + M * y - m ^ 2 = 0) : y ≤ m ^ 2 / M := by
  rw [le_div_iff₀ hM]; nlinarith [sq_nonneg y]
theorem seesaw_number : (100 : ℝ) ^ 2 / 2e14 * 1e9 = 0.05 := by norm_num
theorem photon_line (m E1 E2 : ℝ) (h : E1 + E2 = m) (e : E1 = E2) : E1 = m / 2 := by linarith

theorem invisible_width : |((2495.2 - 1744.4 - 3 * 83.98) / 167.2 : ℝ) - 2.984| < 0.001 := by
  rw [abs_lt]; constructor <;> norm_num
theorem oscillation_length : (2.479 : ℝ) < 3.1415 / 1.267 ∧ 3.1416 / 1.267 < (2.480 : ℝ) := by constructor <;> norm_num
theorem seesaw_exact (M m : ℝ) :
    ((M + √(M ^ 2 + 4 * m ^ 2)) / 2) ^ 2 - M * ((M + √(M ^ 2 + 4 * m ^ 2)) / 2) - m ^ 2 = 0 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ M ^ 2 + 4 * m ^ 2 by positivity)
  linear_combination (1 / 4) * h
theorem seesaw_small : (10.198 : ℝ) ^ 2 < 104 ∧ (104 : ℝ) < 10.199 ^ 2 ∧ ((10 - 10.198) / 2 : ℝ) = -0.099 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num
/-- m⁴ for ρ = 6.77e-21 kg/m³ and v = 30 km/s lies between (170 eV)⁴ and (173 eV)⁴ -/
theorem tremaine_gunn :
    (170 * 1.78266e-36 : ℝ) ^ 4 < 3 * 3.14159 ^ 2 * (1.05457e-34) ^ 3 * 6.77e-21 / (3e4) ^ 3 ∧
      3 * 3.14159 ^ 2 * (1.05457e-34) ^ 3 * 6.77e-21 / (3e4) ^ 3 < (173 * 1.78266e-36 : ℝ) ^ 4 := by
  constructor <;> norm_num
theorem one_species : (0.227 : ℝ) ^ 3 < (7 / 8) ^ 3 * (4 / 11) ^ 4 ∧ (7 / 8 : ℝ) ^ 3 * (4 / 11) ^ 4 < 0.2272 ^ 3 := by
  constructor <;> norm_num

theorem earth_resonance : (1 / (2 * 1e-13) : ℝ) = 5e12 := by norm_num

end

end WikiPhysics.SterileNeutrino
