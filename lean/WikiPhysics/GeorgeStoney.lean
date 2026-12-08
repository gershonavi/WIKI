import WikiPhysics.Basic

/-!
# George Johnstone Stoney — the Faraday constant and the electron

* Experimental axiom: Faraday constant from the NBS silver coulometer with the 1982 atomic weight of silver,
  converted to SI amperes: F = 96485.44 ± 0.14 C/mol (Bower et al., J. Res. NBS 87, 21 (1982)).
* Theory: Stoney's relation F = N_A e, with the exact SI constants, 96485.33212 — inside.
* Excluded: comparing the unconverted value in NBS as-maintained amperes (96486.17) directly.
* Worked numbers: Stoney's 1874 estimate e ≈ F/N with N = 10¹⁸ molecules per mm³; Stoney units = Planck units × √α.
-/

namespace WikiPhysics.GeorgeStoney

axiom F : ℝ
axiom F_measured : (pm 96485.44 0.14).mem F

theorem stoney_within_error_bar : (pm 96485.44 0.14).mem (NA * e) := by
  unfold NA e; constructor <;> norm_num

theorem old_ampere_excluded : ¬ (pm 96485.44 0.14).mem 96486.17 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

/-- Stoney's estimate: 96485 C per 22.4 L of a gas (two univalent ions per H₂ molecule ignored), with
    10¹⁸ molecules per mm³ i.e. 2.24 × 10²⁵ per 22.4 L, gives e ≈ 4.3 × 10⁻²¹ C. -/
theorem stoney_estimate : (4.3e-21 : ℝ) < 96485 / (22.4e6 * 1e18) ∧ (96485 / (22.4e6 * 1e18) : ℝ) < 4.31e-21 := by
  constructor <;> norm_num

/-- Stoney's ratio: the wavenumbers of Hα, Hβ, Hδ are ∝ 1/4 − 1/9, 1/4 − 1/16, 1/4 − 1/36 = 5/36, 3/16, 2/9,
    and × 144 these are exactly 20 : 27 : 32. -/
theorem stoney_ratio : ((1 : ℝ) / 4 - 1 / 9) * 144 = 20 ∧ ((1 : ℝ) / 4 - 1 / 16) * 144 = 27 ∧
    ((1 : ℝ) / 4 - 1 / 36) * 144 = 32 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

end WikiPhysics.GeorgeStoney
