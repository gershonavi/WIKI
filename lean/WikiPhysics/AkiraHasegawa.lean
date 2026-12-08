import WikiPhysics.Basic

/-!
# Akira Hasegawa — the soliton scale of an optical fibre (consistency check)

* Experimental axiom: β₂/γ of Corning SMF-28 at 1550 nm, measured from continuum generation through an NLS
  balance law: −16.6 ± 0.2 ps² W (Castelló-Lurbe et al., Opt. Lett. 45, 4268 (2020)).
* Comparison (consistency check, flagged): the nominal value from fibre specifications, −18 ± 3 ps² W, agrees
  only within the combined uncertainty √(0.2² + 3²) ≈ 3.0; we therefore test it against the combined bar.
* Excluded: normal dispersion (β₂/γ > 0), which allows no bright soliton, and zero dispersion.
* Worked identities: the fundamental soliton sech solves the NLS; P₁T₀² = |β₂|/γ; the MI gain peak.
-/

namespace WikiPhysics.AkiraHasegawa

axiom ratio : ℝ
axiom ratio_measured : (pm (-16.6) 0.2).mem ratio

theorem combined_error : (3.0 : ℝ) ^ 2 < 0.2 ^ 2 + 3 ^ 2 ∧ (0.2 : ℝ) ^ 2 + 3 ^ 2 < 3.01 ^ 2 := by
  constructor <;> norm_num

theorem nominal_consistent : (pm (-16.6) 3.01).mem (-18) := by constructor <;> norm_num

theorem normal_dispersion_excluded (r : ℝ) (hr : 0 ≤ r) : ¬ (pm (-16.6) 0.2).mem r := by
  rintro ⟨_, h2⟩; change r ≤ (-16.6:ℝ) + 0.2 at h2; linarith

/-- With β₂/γ = −16.6 ps² W and T₀ = 3.9711 ps the fundamental soliton power is about 1.05 W. -/
theorem soliton_power : (1.052 : ℝ) < 16.6 / 3.9711 ^ 2 ∧ (16.6 / 3.9711 ^ 2 : ℝ) < 1.053 := by
  constructor <;> norm_num

/-- sech'' = sech − 2 sech³ makes u = sech(t) e^{iz/2} solve i u_z + ½ u_tt + |u|² u = 0:
    −½ s + ½ (s − 2 s³) + s³ = 0. -/
theorem nls_soliton (s : ℝ) : -(1 / 2) * s + (1 / 2) * (s - 2 * s ^ 3) + s ^ 3 = 0 := by ring

/-- MI: Ω_max = √(2γP₀/|β₂|) with γ = 1.2, P₀ = 5, |β₂| = 21: Ω² = 12/21. -/
theorem mi_peak : (0.7559 : ℝ) ^ 2 < 2 * 1.2 * 5 / 21 ∧ (2 * 1.2 * 5 / 21 : ℝ) < 0.7560 ^ 2 := by
  constructor <;> norm_num

end WikiPhysics.AkiraHasegawa
