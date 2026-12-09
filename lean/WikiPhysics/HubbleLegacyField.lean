import WikiPhysics.Basic

/-!
# Hubble Legacy Field — looking back in time

* Experimental axiom: CMB temperature at z = 0.89 from molecular excitation in the absorber towards PKS 1830−211,
  5.08 ± 0.10 K (S. Muller et al., A&A 551, A109 (2013)).
* Theory: adiabatic expansion of a blackbody, T(z) = T₀(1 + z), T₀ = 2.7255 K → 5.151 K — inside.
* Excluded: no evolution (2.7255 K).
* Worked numbers: Tolman dimming 10 log₁₀(1 + z) at z = 5.8 (> 8.3 mag), the galaxy density 265000/625,
  the Hubble time 977.8/67.4 Gyr.
-/

namespace WikiPhysics.HubbleLegacyField

axiom Tz : ℝ
axiom Tz_measured : (pm 5.08 0.10).mem Tz

theorem scaling_within_error_bar : (pm 5.08 0.10).mem (2.7255 * (1 + 0.89)) := by
  constructor <;> norm_num

theorem no_evolution_excluded : ¬ (pm 5.08 0.10).mem 2.7255 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

/-- Tolman dimming: (1 + z)⁴ at z = 5.8 exceeds 10^{3.3} ≈ 1995 (i.e. more than 8.25 magnitudes). -/
theorem tolman_dimming : (1995 : ℝ) < (1 + 5.8) ^ 4 ∧ (1 + 5.8 : ℝ) ^ 4 < 2200 := by
  constructor <;> norm_num

theorem galaxy_density : (265000 : ℝ) / (25 * 25) = 424 := by norm_num

theorem hubble_time : (14.5 : ℝ) < 977.8 / 67.4 ∧ (977.8 / 67.4 : ℝ) < 14.51 := by
  constructor <;> norm_num

/-- Blackbody temperature after stretching every wavelength by s = 1 + z: Wien peak λ T = b is preserved
when T ↦ T/s and λ ↦ λ s. -/
theorem wien_preserved (b s T : ℝ) (hs : s ≠ 0) (hT : T ≠ 0) : (b / T * s) * (T / s) = b := by
  field_simp

end WikiPhysics.HubbleLegacyField
