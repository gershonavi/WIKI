import WikiPhysics.Basic

/-!
# גילוי הנייטרון (Discovery of the neutron)

Counting arguments behind the failure of the proton–electron model, and the
Chadwick–Goldhaber estimate of the deuteron binding energy.
-/

namespace WikiPhysics.Neutron

/-- A system of `n` spin-½ particles has integer total spin iff `n` is even
(twice the spin has the parity of `n`). -/
def integerSpin (n : ℕ) : Prop := Even n

/-- Proton–electron model of ¹⁴N: 14 protons + 7 electrons = 21 fermions → half-integer spin,
contradicting the measured spin 1. -/
theorem pe_model_N14 : ¬ integerSpin (14 + 7) := by
  unfold integerSpin; decide

/-- Proton–neutron model of ¹⁴N: 7 protons + 7 neutrons = 14 fermions → integer spin,
consistent with the measured spin 1. -/
theorem pn_model_N14 : integerSpin (7 + 7) := by
  unfold integerSpin; decide

/-- Uncertainty estimate: an electron confined to Δx ≈ 10⁻¹⁴ m has p ≳ ħ/Δx, so
pc ≳ ħc/Δx ≈ 197.327 MeV·fm / 10 fm ≈ 20 MeV; with Δx ≈ 5 fm one gets ≈ 40 MeV. -/
theorem confinement_energy : (197.327 : ℝ) / 5 > 39 ∧ (197.327 : ℝ) / 10 > 19 := by
  constructor <;> norm_num

/-! ## Deuteron photodisintegration (Chadwick & Goldhaber, 1935)

γ + d → p + n. With a 2.62 MeV gamma ray (thallium-208) and equal proton and neutron
kinetic energies T each: B = E_γ − 2T (recoil of the pair neglected). -/

/-- Binding energy from the gamma energy and the proton kinetic energy. -/
def binding (Eγ T : ℝ) : ℝ := Eγ - 2 * T

/-- With T = 0.24 MeV: B ≈ 2.14 MeV ("about 2.1 MeV"). -/
theorem deuteron_binding : binding 2.62 0.24 = 2.14 := by unfold binding; norm_num

/-- The neutron is heavier than the proton: 939.565 > 938.272 MeV, so a bound
proton + electron (938.272 + 0.511 = 938.783 MeV) is lighter than a neutron, and a free
neutron can decay into a proton, an electron and an antineutrino. -/
theorem neutron_can_decay : (938.272 : ℝ) + 0.511 < 939.565 := by norm_num

/-! ## Chadwick (1932): the mass of the neutral particle from recoil speeds

A head-on elastic collision of a projectile of mass m and speed u with a nucleus of mass M
gives the nucleus the speed 2 m u / (m + M). So the ratio of the maximum recoil speeds of
hydrogen (M = 1) and nitrogen (M = 14) nuclei is (m + 14) / (m + 1), independent of u. -/

/-- Recoil speed of a nucleus of mass M hit head-on by mass m with speed u. -/
noncomputable def recoil (m M u : ℝ) : ℝ := 2 * m * u / (m + M)

theorem recoil_ratio (m u : ℝ) (hm : 0 < m) (hu : u ≠ 0) :
    recoil m 1 u / recoil m 14 u = (m + 14) / (m + 1) := by
  unfold recoil
  have h1 : m + 1 ≠ 0 := by linarith
  have h14 : m + 14 ≠ 0 := by linarith
  field_simp

/-- Measured ratio (axiom): u_H = 3.3 × 10⁹ cm/s, u_N = 4.7 × 10⁸ cm/s, with the nitrogen
speed uncertain by about 10 %, so u_H/u_N lies between 6.38 and 7.80. -/
axiom ratio_exp : ℝ
axiom ratio_exp_bar : 3.3e9 / (4.7e8 * 1.1) ≤ ratio_exp ∧ ratio_exp ≤ 3.3e9 / (4.7e8 * 0.9)

/-- Theory: a neutral particle with the mass of the proton (m = 1) predicts 15/2 = 7.5,
inside the measured error bar. -/
theorem neutron_mass_one_within_error_bar :
    3.3e9 / (4.7e8 * 1.1) ≤ ((1 : ℝ) + 14) / (1 + 1) ∧
      ((1 : ℝ) + 14) / (1 + 1) ≤ 3.3e9 / (4.7e8 * 0.9) := by
  constructor <;> norm_num

/-- A gamma-ray photon cannot be the explanation: to give a proton 5.7 MeV by Compton
scattering it needs E with 2E²/(2E + m_p c²) = 5.7 MeV (m_p c² = 938.3 MeV), i.e. E between
54 and 55 MeV, far above any energy available from Po-α + Be (about 11 MeV at most: 5.3 MeV of the α plus the reaction energy Q = 5.7 MeV). For
5 MeV protons (the Joliot-Curie figure) E is about 51 MeV. -/
theorem compton_needs_about_55_MeV :
    2 * (54 : ℝ) ^ 2 / (2 * 54 + 938.3) < 5.7 ∧ 5.7 < 2 * (55 : ℝ) ^ 2 / (2 * 55 + 938.3) := by
  constructor <;> norm_num

theorem compton_5MeV_needs_about_51_MeV :
    2 * (50 : ℝ) ^ 2 / (2 * 50 + 938.3) < 5 ∧ 5 < 2 * (52 : ℝ) ^ 2 / (2 * 52 + 938.3) := by
  constructor <;> norm_num

end WikiPhysics.Neutron
