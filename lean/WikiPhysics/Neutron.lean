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

end WikiPhysics.Neutron
