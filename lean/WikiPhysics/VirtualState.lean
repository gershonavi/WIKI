import WikiPhysics.Basic

/-!
# Virtual state — Rayleigh scattering as a sum over virtual states

* Experimental axiom: measured Rayleigh cross-sections of N₂, Ar, O₂ and air agree with refractive-index
  theory to 0.2 ± 0.4 %, i.e. σ_meas/σ_theory = 1.002 ± 0.004 (Thalman et al., JQSRT 147, 171 (2014)).
* Theory: the Kramers–Heisenberg sum over all virtual intermediate states equals the dynamic polarizability,
  so the ratio is 1 — inside.
* Excluded: dropping the anisotropic part of the sum (King factor F_K = 1.034 + 3.17 × 10⁻⁴/λ², 1.0351 at 532 nm).
* Worked numbers: λ⁻⁴ blue/red ratio, lifetime of a virtual state ħ/ΔE, the n–p singlet virtual state.
-/

namespace WikiPhysics.VirtualState

axiom ratio : ℝ
axiom ratio_measured : (pm 1.002 0.004).mem ratio

theorem kramers_heisenberg_within_error_bar : (pm 1.002 0.004).mem 1 := by
  constructor <;> norm_num

theorem no_king_factor_excluded : ¬ (pm 1.002 0.004).mem (1.034 + 3.17e-4 / 0.532 ^ 2) := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem blue_red : (5.85 : ℝ) < (700 / 450) ^ 4 ∧ ((700 : ℝ) / 450) ^ 4 < 5.86 := by
  constructor <;> norm_num

/-- Energy–time: ħ/ΔE for a 3.67 eV detuning is 0.18 fs. -/
theorem lifetime : (1.79e-16 : ℝ) < 6.582119569e-16 / 3.67 ∧ (6.582119569e-16 : ℝ) / 3.67 < 1.80e-16 := by
  constructor <;> norm_num

/-- n–p singlet, zero range: |E| = (ħc)²/(2 μc² a²) with a = −23.74 fm, μc² = 469.459 MeV: 73.6 keV. -/
theorem np_virtual_state : (0.0735 : ℝ) < 197.327 ^ 2 / (2 * 469.459 * 23.74 ^ 2) ∧
    (197.327 : ℝ) ^ 2 / (2 * 469.459 * 23.74 ^ 2) < 0.0736 := by
  constructor <;> norm_num

/-- Raman Stokes and anti-Stokes lines of N₂ (2331 cm⁻¹) for 532 nm excitation. -/
theorem raman : (607.3 : ℝ) < 1e7 / (1e7 / 532 - 2331) ∧ (1e7 : ℝ) / (1e7 / 532 - 2331) < 607.4 ∧
    (473.3 : ℝ) < 1e7 / (1e7 / 532 + 2331) ∧ (1e7 : ℝ) / (1e7 / 532 + 2331) < 473.4 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

end WikiPhysics.VirtualState
