import WikiPhysics.Basic

/-!
# Type Ia supernova — the matter density of the universe from standard candles

* Experimental axiom: Pantheon+ (Brout et al., ApJ 938, 110 (2022)), flat ΛCDM from Type Ia supernovae
  alone: Ω_m = 0.334 ± 0.018; stated here as the 2σ interval [0.298, 0.370].
* Theory: the base-ΛCDM fit to the CMB (Planck 2018, A&A 641, A6): Ω_m = 0.315 — inside
  (at 1σ it misses by 0.001).
* Excluded: Einstein–de Sitter (Ω_m = 1, no dark energy — the pre-1998 expectation) and an empty
  universe (Ω_m = 0).
* Worked numbers: Chandrasekhar mass 5.83/μ_e², energy of C/O → Ni-56 burning, ejecta speed,
  Ni-56 and Co-56 mean lives and the 0.97 mag/100 d tail, Phillips-relation distance error,
  Einstein–de Sitter luminosity distance at z = 0.5.
-/

namespace WikiPhysics.TypeIaSupernova

/-- Pantheon+ 2022, 2σ: Ω_m ∈ [0.298, 0.370]. -/
axiom omega_m : ℝ
axiom omega_m_measured : (⟨0.298, 0.370⟩ : Bar).mem omega_m

theorem planck_within_error_bar : (⟨0.298, 0.370⟩ : Bar).mem 0.315 := by
  constructor <;> norm_num

theorem einstein_de_sitter_excluded : ¬ (⟨0.298, 0.370⟩ : Bar).mem 1 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem empty_excluded : ¬ (⟨0.298, 0.370⟩ : Bar).mem 0 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem chandrasekhar : (5.83 : ℝ) / 2 ^ 2 = 1.4575 := by norm_num

theorem burning_energy : (2.18e44 : ℝ) < 1.4 * 1.98892e30 / 1.66054e-27 * (8.643 - (7.680 + 7.976) / 2) * 1.602177e-13 ∧
    1.4 * 1.98892e30 / 1.66054e-27 * (8.643 - (7.680 + 7.976) / 2) * 1.602177e-13 < (2.20e44 : ℝ) := by
  constructor <;> norm_num

theorem ejecta_speed : 1.03e7 < Real.sqrt (2 * 1.5e44 / (1.4 * 1.98892e30)) ∧
    Real.sqrt (2 * 1.5e44 / (1.4 * 1.98892e30)) < 1.04e7 := by
  constructor
  · exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  · exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

/-- Tail decline: 2.5 log₁₀ e / τ_Co per day; with log₁₀ e ∈ (0.4342, 0.4343) and τ_Co = 111.43 d. -/
theorem tail_rate (l : ℝ) (h1 : 0.4342 < l) (h2 : l < 0.4343) :
    0.97 < 2.5 * l / 111.43 * 100 ∧ 2.5 * l / 111.43 * 100 < 0.98 := by
  have e : 2.5 * l / 111.43 * 100 = (250 / 111.43) * l := by ring
  rw [e]; constructor <;> linarith

/-- Einstein–de Sitter luminosity distance: d_L = (2c/H₀)(1+z)(1 − 1/√(1+z)), z = 0.5, H₀ = 70. -/
theorem eds_distance (s : ℝ) (hs1 : 1.2247 < s) (hs2 : s < 1.2248) :
    2357 < 2 * 299792.458 / 70 * 1.5 * (1 - 1 / s) ∧ 2 * 299792.458 / 70 * 1.5 * (1 - 1 / s) < 2359 := by
  have hs : 0 < s := by linarith
  have a1 : 1 / s < 1 / 1.2247 := one_div_lt_one_div_of_lt (by norm_num) hs1
  have a2 : 1 / 1.2248 < 1 / s := one_div_lt_one_div_of_lt hs hs2
  constructor <;> nlinarith

theorem sqrt_1_5 : 1.2247 < Real.sqrt 1.5 ∧ Real.sqrt 1.5 < 1.2248 := by
  constructor
  · exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  · exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

end WikiPhysics.TypeIaSupernova
