import WikiPhysics.Basic

/-!
# Hendrik Wade Bode — feedback amplifiers and the Nyquist noise floor

* Experimental axiom (substitute, flagged in the article): Boltzmann constant from Johnson-noise thermometry,
  k = 1.3806429(69) × 10⁻²³ J/K (Flowers-Jacobs et al., Metrologia 54, 730 (2017)). No published measurement
  with ± of Bode's own gain–phase relation was found; Nyquist's noise formula is the noise floor of the same
  Bell Labs feedback amplifiers.
* Theory: ⟨V²⟩ = 4kTRΔf with the exact SI k = 1.380649 × 10⁻²³ — inside.
* Excluded: a factor-of-two error in the noise formula (k/2 or 2k).
* Worked identities: single-pole asymptotes, the three-pole loop margins, Black's feedback formula.
-/

namespace WikiPhysics.HendrikBode

axiom kJNT : ℝ
axiom kJNT_measured : (pm 1.3806429e-23 0.0000069e-23).mem kJNT

theorem nyquist_within_error_bar : (pm 1.3806429e-23 0.0000069e-23).mem kB := by
  unfold kB; constructor <;> norm_num

theorem factor_two_excluded : ¬ (pm 1.3806429e-23 0.0000069e-23).mem (2 * kB) ∧
    ¬ (pm 1.3806429e-23 0.0000069e-23).mem (kB / 2) := by
  unfold kB; constructor <;> (rintro ⟨h1, h2⟩; revert h1 h2; norm_num)

/-- Three-pole loop L = 4/(1+s)³: phase −180° at ω = √3, where |L| = 4/√((1+3)³) = 1/2: gain margin 2 (6.02 dB). -/
theorem gain_margin : (4 : ℝ) / Real.sqrt ((1 + 3) ^ 3) = 1 / 2 := by
  rw [show ((1:ℝ) + 3) ^ 3 = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num

/-- Black's feedback: A/(1 + Aβ) with A = 10⁵, β = 0.01 is 99.90; a 10 % drop in A changes it by only 0.011 %. -/
theorem black_feedback : (99.90 : ℝ) < 1e5 / (1 + 1e5 * 0.01) ∧ (1e5 / (1 + 1e5 * 0.01) : ℝ) < 99.91 ∧
    (99.888 : ℝ) < 9e4 / (1 + 9e4 * 0.01) ∧ (9e4 / (1 + 9e4 * 0.01) : ℝ) < 99.890 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Johnson noise of 1 kΩ at 300 K in 10 kHz: ⟨V²⟩ = 4kTRΔf ∈ (0.406 μV, 0.408 μV)². -/
theorem johnson_noise : (0.406e-6 : ℝ) ^ 2 < 4 * kB * 300 * 1e3 * 1e4 ∧ 4 * kB * 300 * 1e3 * 1e4 < (0.408e-6 : ℝ) ^ 2 := by
  unfold kB; constructor <;> norm_num

end WikiPhysics.HendrikBode
