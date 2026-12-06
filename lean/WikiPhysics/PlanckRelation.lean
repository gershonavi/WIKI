import WikiPhysics.Basic

/-!
# Planck relation (יחס פלאנק–איינשטיין)

* hc/e = 1239.84… eV·nm (exact SI constants): between 1239.84 and 1239.85.
* Photon energies: 532 nm ∈ (2.330, 2.331) eV; a 1 mW, 532 nm pointer emits between
  2.67·10¹⁵ and 2.68·10¹⁵ photons per second.
* The 21 cm hydrogen line, ν = 1420.405751768 MHz: E = hν between 5.874 and 5.875 µeV;
  λ = c/ν between 21.106 and 21.107 cm.
* Balmer-α (vacuum 656.47 nm, Bohr condition ΔE = hν): ΔE between 1.8886 and 1.8887 eV,
  which equals (1/4 − 1/9)·13.6 eV to the stated rounding: 13.598·5/36 ∈ (1.8886, 1.8887).
* **de Broglie** for a 54 eV electron: λ = h/√(2mₑeV) between 0.1668 and 0.1670 nm.
  Davisson–Germer measured 0.165 ± 0.003 nm — inside. Treating the electron like a photon
  (λ = hc/E = 22.96 nm) is excluded.
-/

namespace WikiPhysics.PlanckRelation

theorem hc_over_e : (1239.84e-9 : ℝ) < h * c / e ∧ h * c / e < 1239.85e-9 := by
  unfold h c e; constructor <;> norm_num

theorem green_photon : (2.330 : ℝ) < h * c / 532e-9 / e ∧ h * c / 532e-9 / e < 2.331 := by
  unfold h c e; constructor <;> norm_num

theorem pointer_photons : (2.67e15 : ℝ) < 1e-3 / (h * c / 532e-9) ∧ 1e-3 / (h * c / 532e-9) < 2.68e15 := by
  unfold h c; constructor <;> norm_num

theorem hydrogen_21cm : (5.874e-6 : ℝ) < h * 1420.405751768e6 / e ∧ h * 1420.405751768e6 / e < 5.875e-6 ∧
    (0.21106 : ℝ) < c / 1420.405751768e6 ∧ c / 1420.405751768e6 < 0.21107 := by
  unfold h c e; refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

theorem balmer_alpha_energy : (1.8886 : ℝ) < h * c / 656.47e-9 / e ∧ h * c / 656.47e-9 / e < 1.8887 ∧
    (1.8886 : ℝ) < 13.598 * (1 / 4 - 1 / 9) ∧ 13.598 * (1 / 4 - 1 / 9) < (1.8887 : ℝ) := by
  unfold h c e; refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-- de Broglie wavelength of a 54 eV electron, metres. -/
noncomputable def lambda54 : ℝ := h / Real.sqrt (2 * 9.1093837139e-31 * e * 54)

theorem lambda54_bounds : (0.1668e-9 : ℝ) < lambda54 ∧ lambda54 < 0.1670e-9 := by
  unfold lambda54 h e
  have hs : 0 < Real.sqrt (2 * 9.1093837139e-31 * 1.602176634e-19 * 54) := Real.sqrt_pos.mpr (by norm_num)
  have l : (3.9701e-24 : ℝ) < Real.sqrt (2 * 9.1093837139e-31 * 1.602176634e-19 * 54) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have u : Real.sqrt (2 * 9.1093837139e-31 * 1.602176634e-19 * 54) < 3.9703e-24 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor
  · rw [lt_div_iff₀ hs]; nlinarith
  · rw [div_lt_iff₀ hs]; nlinarith

axiom dgWavelength : ℝ
axiom dgWavelength_bar : (pm 0.165e-9 0.003e-9).mem dgWavelength

theorem de_broglie_within_error_bar : (pm 0.165e-9 0.003e-9).mem lambda54 := by
  obtain ⟨l, u⟩ := lambda54_bounds
  constructor
  · show (0.165e-9 : ℝ) - 0.003e-9 ≤ lambda54; linarith
  · show lambda54 ≤ (0.165e-9 : ℝ) + 0.003e-9; linarith

theorem photon_formula_excluded : ¬ (pm 0.165e-9 0.003e-9).mem (h * c / (54 * e)) := by
  unfold h c e; rintro ⟨h1, h2⟩; revert h1 h2; norm_num

end WikiPhysics.PlanckRelation
