import Mathlib

/-!
# Size of an elementary particle

Theory: ⟨r²⟩ = -6 dG/dQ² at Q² = 0. For the dipole G = (1 + Q²/Λ²)^-2,
⟨r²⟩ = 12/Λ², and with Λ² = 0.71 GeV² and ħc = 0.19733 GeV·fm, r ≈ 0.811 fm.
Limits on structure: r ≲ ħc/Λ.

Experimental axiom: CODATA 2022 proton charge radius r_p = 0.84075 ± 0.00064 fm.
Result: the dipole-fit radius lies outside this bar (excluded): the dipole
describes G over a wide Q² range, not its exact slope at zero.
-/

namespace WikiPhysics.ParticleSize

noncomputable section

def hbarc : ℝ := 0.19733

/-- rms radius (fm) of the dipole form factor with scale Λ² (GeV²) -/
def dipoleRadius (L2 : ℝ) : ℝ := Real.sqrt (12 / L2) * hbarc

/-- the dipole slope at zero: G(Q²) = (1 + Q²/L2)^-2 has derivative -2/L2 at 0 -/
theorem dipole_slope (L2 : ℝ) (hL : 0 < L2) :
    HasDerivAt (fun x : ℝ => ((1 + x / L2) ^ 2)⁻¹) (-2 / L2) 0 := by
  have h1 : HasDerivAt (fun x : ℝ => 1 + x / L2) (1 / L2) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).div_const L2).const_add 1
  have h2 := h1.pow 2
  have h3 := h2.inv (by norm_num)
  convert h3 using 1
  first | (simp; ring) | simp | (field_simp; ring)

/-- moment check for ρ = a³/(8π) e^{-ar}: (a³/2)·(24/a⁵) = 12/a² -/
theorem moment_algebra (a : ℝ) (ha : a ≠ 0) : a ^ 3 / 2 * (24 / a ^ 5) = 12 / a ^ 2 := by
  first | (field_simp; ring) | field_simp

theorem dipole_radius_bounds : 0.810 < dipoleRadius 0.71 ∧ dipoleRadius 0.71 < 0.812 := by
  unfold dipoleRadius hbarc
  have s1 : (4.1105 : ℝ) < Real.sqrt (12 / 0.71) := by
    rw [show (4.1105 : ℝ) = Real.sqrt (4.1105 ^ 2) by rw [Real.sqrt_sq]; norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have s2 : Real.sqrt (12 / 0.71) < 4.1115 := by
    rw [show (4.1115 : ℝ) = Real.sqrt (4.1115 ^ 2) by rw [Real.sqrt_sq]; norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  constructor <;> nlinarith

/-- CODATA 2022 proton radius (fm) -/
axiom rp : ℝ
axiom rp_bar : 0.84011 ≤ rp ∧ rp ≤ 0.84139

theorem dipole_excluded : dipoleRadius 0.71 < rp := by
  linarith [dipole_radius_bounds.2, rp_bar.1]

/-- g-2 bound: Λ = m_e / 1e-6 = 511 GeV gives r < 3.9e-4 fm -/
theorem g2_limit : hbarc / 511 < 3.9e-4 := by unfold hbarc; norm_num

/-- LEP: Λ = 10 TeV gives r < 2e-5 fm = 2e-20 m -/
theorem lep_limit : hbarc / 10000 < 2e-5 := by unfold hbarc; norm_num

end

end WikiPhysics.ParticleSize
