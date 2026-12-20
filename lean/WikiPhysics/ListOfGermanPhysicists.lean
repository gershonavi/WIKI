import WikiPhysics.Basic

/-!
# List of German physicists — the von Klitzing constant

* Experimental axiom: R_K = h/e² as measured before the 2019 redefinition,
  25812.8074555 ± 0.0000059 Ω (CODATA 2014); the bar is the stated standard uncertainty.
* Within: h/e² computed from the exact 2019 values of h and e (a consistency check).
* Excluded: the conventional value R_K-90 = 25812.807 Ω used in electrical metrology from
  1990 to 2019 (77 standard uncertainties away).
* Worked numbers: Wien's displacement constant hc/(4.965 k), the Mössbauer recoil energy of
  ⁵⁷Fe, and Fahrenheit's scale.
-/

namespace WikiPhysics.ListOfGermanPhysicists

/-- The von Klitzing constant in ohm. -/
axiom RK : ℝ
axiom codata_2014 : (pm 25812.8074555 0.0000059).mem RK

/-- h/e² with the exact SI values. -/
noncomputable def hOverE2 : ℝ := 6.62607015e-34 / (1.602176634e-19) ^ 2

theorem exact_si_within_error_bar : (pm 25812.8074555 0.0000059).mem hOverE2 := by
  unfold hOverE2; constructor <;> norm_num

theorem rk90_excluded : ¬ (pm 25812.8074555 0.0000059).mem (25812.807 : ℝ) := by
  rintro ⟨h, _⟩; norm_num at h

/-- The measured value exceeds R_K-90 by more than 0.00045 Ω. -/
theorem rk_above_rk90 : 25812.807 + 0.00045 < RK := by
  obtain ⟨h, _⟩ := codata_2014
  change (25812.8074555 : ℝ) - 0.0000059 ≤ RK at h
  linarith

/-- Wien's displacement constant hc/(4.965114 k): between 2.8977 and 2.8978 mm·K. -/
theorem wien_constant : (2.8977e-3 : ℚ) < 6.62607015e-34 * 299792458 / (4.965114 * 1.380649e-23) ∧
    (6.62607015e-34 : ℚ) * 299792458 / (4.965114 * 1.380649e-23) < 2.8978e-3 := by
  constructor <;> norm_num

/-- Sun at 5772 K peaks between 502 and 503 nm. -/
theorem sun_peak : (502e-9 : ℚ) < 2.89777e-3 / 5772 ∧ (2.89777e-3 : ℚ) / 5772 < 503e-9 := by
  constructor <;> norm_num

/-- Mössbauer: recoil of a free ⁵⁷Fe nucleus emitting 14.4 keV, E² / (2 M c²) with
M c² = 56.935 × 931.494 MeV: between 1.95 and 1.96 meV. -/
theorem mossbauer_recoil : (1.95e-3 : ℚ) < 14400 ^ 2 / (2 * 56.935 * 931.494e6) ∧
    (14400 : ℚ) ^ 2 / (2 * 56.935 * 931.494e6) < 1.96e-3 := by
  constructor <;> norm_num

/-- Fahrenheit: 37 °C is 98.6 °F, and the two scales meet at −40. -/
theorem fahrenheit : (9 / 5 : ℚ) * 37 + 32 = 98.6 ∧ (9 / 5 : ℚ) * (-40) + 32 = -40 := by
  norm_num

end WikiPhysics.ListOfGermanPhysicists
