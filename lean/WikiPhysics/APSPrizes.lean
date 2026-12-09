import WikiPhysics.Basic

/-!
# List of APS prizes and awards — the Davisson–Germer experiment and two worked examples

* Experimental axiom: electron wavelength from the 1927 Davisson–Germer diffraction peak,
  λ = d sin φ = 0.215 nm × sin 50° = 0.165 nm. The ± 0.003 nm bar is our estimate: it corresponds to about
  ± 1.3° in the peak angle (0.215 cos 50° × π/180 ≈ 0.0024 nm per degree); it is not an error quoted in the paper.
* Theory: de Broglie, λ = h/√(2 m_e E) = 1.2264/√E nm, at E = 54 eV gives 0.1669 nm, inside the bar.
* Excluded: the wavelength of a photon of the same energy, 1239.84/54 ≈ 23 nm.
* Worked numbers: Landauer's bound k_B T ln 2 at 300 K, and the ionospheric plasma frequency.
-/

namespace WikiPhysics.APSPrizes

axiom lambdaDG : ℝ
axiom lambdaDG_measured : (pm 0.165 0.003).mem lambdaDG

noncomputable def deBroglie (E : ℝ) : ℝ := 1.2264 / Real.sqrt E

theorem sqrt54 : 7.348 < Real.sqrt 54 ∧ Real.sqrt 54 < 7.3485 := by
  constructor
  · apply Real.lt_sqrt_of_sq_lt; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem de_broglie_within_error_bar : (pm 0.165 0.003).mem (deBroglie 54) := by
  obtain ⟨s1, s2⟩ := sqrt54
  have hs : 0 < Real.sqrt 54 := by linarith
  unfold deBroglie
  constructor
  · change (0.165:ℝ) - 0.003 ≤ _
    rw [le_div_iff₀ hs]; nlinarith
  · change _ ≤ (0.165:ℝ) + 0.003
    rw [div_le_iff₀ hs]; nlinarith

theorem photon_excluded : ¬ (pm 0.165 0.003).mem (1239.84 / 54 : ℝ) := by
  rintro ⟨_, h⟩; norm_num at h

/-- The measured wavelength and the de Broglie prediction differ by less than 0.0052 nm. -/
theorem agreement : |lambdaDG - deBroglie 54| < 0.0052 := by
  obtain ⟨h1, h2⟩ := lambdaDG_measured
  change (0.165:ℝ) - 0.003 ≤ lambdaDG at h1
  change lambdaDG ≤ (0.165:ℝ) + 0.003 at h2
  obtain ⟨d1, d2⟩ := de_broglie_within_error_bar
  change (0.165:ℝ) - 0.003 ≤ deBroglie 54 at d1
  change deBroglie 54 ≤ (0.165:ℝ) + 0.003 at d2
  have hl : 0.1669 > deBroglie 54 - 0.0001 ∧ deBroglie 54 > 0.1668 := by
    obtain ⟨s1, s2⟩ := sqrt54
    have hs : 0 < Real.sqrt 54 := by linarith
    unfold deBroglie
    constructor
    · have : 1.2264 / Real.sqrt 54 < 0.16691 := by rw [div_lt_iff₀ hs]; nlinarith
      linarith
    · rw [gt_iff_lt, lt_div_iff₀ hs]; nlinarith
  rw [abs_lt]; constructor <;> linarith

/-- Landauer: k_B · 300 K · ln 2 with ln 2 ∈ (0.6931, 0.6932) lies between 2.870 and 2.872 × 10⁻²¹ J. -/
theorem landauer : (2.870e-21 : ℝ) < 1.380649e-23 * 300 * 0.6931 ∧
    (1.380649e-23 * 300 * 0.6932 : ℝ) < 2.872e-21 := by
  constructor <;> norm_num

/-- Ionosphere: 8.98 kHz × √(10⁶) = 8.98 MHz. -/
theorem ionosphere : 8.98e3 * Real.sqrt (1e6) = (8.98e6 : ℝ) := by
  have : Real.sqrt (1e6 : ℝ) = 1000 := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]; norm_num
  rw [this]; norm_num

end WikiPhysics.APSPrizes
