import WikiPhysics.Basic

/-!
# Attenuation coefficient — water at 1 MeV from the Klein–Nishina cross section

μ = n σ: the linear attenuation coefficient is the number density of scatterers times the
cross section. For 1 MeV photons in water almost all attenuation is Compton scattering on
the electrons, so μ/ρ ≈ n_e σ_KN / ρ, with n_e/ρ = N_A · 10 / 18.015 electrons per gram.

* Constants taken as given: classical electron radius r_e = 2.8179403262 × 10⁻¹³ cm,
  mₑc² = 0.51099895 MeV, N_A, M(H₂O) = 18.015 g/mol.
* The logarithm ln(1 + 2k) = 1.59207 (k = 1 MeV / mₑc²) is taken as given, computed outside
  Lean (true value 1.592068…).
* Axiom: the mass attenuation coefficient of water at 1 MeV, 0.0707 cm²/g, with *our* bar
  ± 0.001. This is the tabulated value (NIST XCOM); the table itself rests on theory that is
  checked against measurements at about the percent level, so the check is weak.
* `klein_nishina_within`: free-electron Klein–Nishina scattering gives μ/ρ inside the bar;
* `thomson_excluded`: the classical Thomson cross section (8π/3) r_e² is far outside it.
-/

namespace WikiPhysics.AttenuationCoefficient

def re : ℝ := 2.8179403262e-13
noncomputable def k : ℝ := 1 / 0.51099895
def L : ℝ := 1.59207
def NA : ℝ := 6.02214076e23

/-- Electrons per gram of water. -/
noncomputable def neRho : ℝ := NA * 10 / 18.015

/-- Klein–Nishina total cross section divided by 2π r_e². -/
noncomputable def bracket : ℝ :=
  (1 + k) / k ^ 2 * (2 * (1 + k) / (1 + 2 * k) - L / k) + L / (2 * k) - (1 + 3 * k) / (1 + 2 * k) ^ 2

noncomputable def muRhoKN : ℝ := neRho * (2 * Real.pi * re ^ 2 * bracket)
noncomputable def muRhoThomson : ℝ := neRho * (8 * Real.pi / 3 * re ^ 2)

def muBar : Bar := ⟨0.0697, 0.0717⟩
axiom muWater : ℝ
axiom muWater_tabulated : muBar.mem muWater

theorem bracket_bounds : (0.4233 : ℝ) < bracket ∧ bracket < 0.4234 := by
  unfold bracket k L
  constructor <;> norm_num

theorem klein_nishina_within : muBar.mem muRhoKN := by
  obtain ⟨b1, b2⟩ := bracket_bounds
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  have hn : neRho * (2 * re ^ 2) = 6.02214076e23 * 10 / 18.015 * (2 * 2.8179403262e-13 ^ 2) := by
    unfold neRho NA re <;> rfl
  have c1 : (0.05308 : ℝ) < neRho * (2 * re ^ 2) := by rw [hn]; norm_num
  have c2 : neRho * (2 * re ^ 2) < (0.05310 : ℝ) := by rw [hn]; norm_num
  have e : muRhoKN = (neRho * (2 * re ^ 2)) * (Real.pi * bracket) := by unfold muRhoKN; ring
  have hpb1 : 3.141592 * 0.4233 < Real.pi * bracket := by nlinarith
  have hpb2 : Real.pi * bracket < 3.141593 * 0.4234 := by nlinarith
  unfold muBar
  rw [e]
  constructor <;> nlinarith

theorem thomson_excluded : ¬ muBar.mem muRhoThomson := by
  have p1 := Real.pi_gt_d6
  have hn : neRho * re ^ 2 = 6.02214076e23 * 10 / 18.015 * 2.8179403262e-13 ^ 2 := by
    unfold neRho NA re <;> rfl
  have c1 : (0.02654 : ℝ) < neRho * re ^ 2 := by rw [hn]; norm_num
  have e : muRhoThomson = (neRho * re ^ 2) * (8 * Real.pi / 3) := by unfold muRhoThomson; ring
  unfold muBar
  rintro ⟨-, h⟩
  rw [e] at h
  nlinarith

end WikiPhysics.AttenuationCoefficient
