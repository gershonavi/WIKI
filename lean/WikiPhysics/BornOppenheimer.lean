import Mathlib
import WikiPhysics.Basic

/-!
# Born–Oppenheimer (adiabatic) approximation (קירוב בורן–אופנהיימר)

What is checked here, and what is not:

* **Experimental axiom.** The fundamental vibrational quantum of the hydrogen molecule H₂,
  the Q₁(0) Raman/infrared line, `ν ≈ 4161.17 cm⁻¹`. The bar `± 0.05 cm⁻¹` is **our** bar,
  chosen generously; the published measurements are far more precise, but the checks below
  are insensitive to the width of the bar.
* **Theory.** The Born–Oppenheimer scaling argument predicts only *orders of magnitude*:
  electronic energies ~ `E_h`, vibrational quanta ~ `(m/M)^{1/2} E_h`, rotational
  constants ~ `(m/M) E_h`. The constants `m_p/m_e = 1836.15267343` and
  `E_h = 219474.6313632 cm⁻¹` are entered as CODATA numerals (their uncertainties are
  irrelevant at this level).
* `vib_within_BO_window` proves `½ √(m/M) < ν/E_h < √(m/M)`, written without square roots as
  `E_h² < 4 (M/m) ν²` and `(M/m) ν² < E_h²`. So the measured quantum lies in the window that
  the scaling argument assigns to vibrations (the actual ratio is ≈ 0.81).
* `vib_not_electronic_not_rotational` is an exclusion check: ν is below `E_h/10` and above
  ten times the rotational scale `E_h (m/M)`.
* `kappa_bounds`: the expansion parameter `κ = (m/M)^{1/4}` lies between 0.15 and 0.16
  (stated as `0.15⁴ < m/M < 0.16⁴`).
* `D2_prediction`: with an isotope-independent potential the harmonic constant of D₂ is
  `ω_e(H₂)/√2`; with `ω_e(H₂) = 4401.21 cm⁻¹` (a spectroscopic constant, entered as a numeral,
  not as an axiom) this lies between 3111 and 3113 cm⁻¹.
* Not formalised: the operator derivation (Born–Huang expansion), the adiabatic theorem,
  conical intersections.
-/

namespace WikiPhysics.BornOppenheimer

open WikiPhysics

noncomputable section

/-- Proton-to-electron mass ratio `M/m` (CODATA numeral). -/
def mpme : ℝ := 1836.15267343

/-- Hartree energy in wavenumbers, cm⁻¹ (CODATA numeral). -/
def Eh : ℝ := 219474.6313632

/-- Measured fundamental vibrational quantum of H₂, cm⁻¹. -/
axiom nu_H2 : ℝ
/-- Our bar: 4161.17 ± 0.05 cm⁻¹. -/
axiom nu_H2_bar : (pm 4161.17 0.05).mem nu_H2

theorem kappa_bounds : (0.15 : ℝ) ^ 4 < 1 / mpme ∧ 1 / mpme < (0.16 : ℝ) ^ 4 := by
  unfold mpme
  constructor <;> norm_num

/-- `½ √(m/M) < ν/E_h < √(m/M)`, squared and with denominators cleared. -/
theorem vib_within_BO_window :
    Eh ^ 2 < 4 * mpme * nu_H2 ^ 2 ∧ mpme * nu_H2 ^ 2 < Eh ^ 2 := by
  obtain ⟨h1, h2⟩ := nu_H2_bar
  simp only [pm] at h1 h2
  have hlo : (4161.12 : ℝ) ^ 2 ≤ nu_H2 ^ 2 := by nlinarith
  have hhi : nu_H2 ^ 2 ≤ (4161.22 : ℝ) ^ 2 := by nlinarith
  unfold Eh mpme
  constructor <;> nlinarith

/-- ν is far below the electronic scale and far above the rotational scale. -/
theorem vib_not_electronic_not_rotational :
    10 * nu_H2 < Eh ∧ 10 * Eh < mpme * nu_H2 := by
  obtain ⟨h1, h2⟩ := nu_H2_bar
  simp only [pm] at h1 h2
  unfold Eh mpme
  constructor <;> nlinarith

lemma sqrt2_bounds : (1.4142 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 1.4143 := by
  constructor
  · have hs := Real.sqrt_lt_sqrt (by norm_num) (show ((1.4142 : ℝ)) ^ 2 < 2 by norm_num)
    rwa [Real.sqrt_sq (by norm_num)] at hs
  · have hs := Real.sqrt_lt_sqrt (by norm_num) (show (2 : ℝ) < (1.4143) ^ 2 by norm_num)
    rwa [Real.sqrt_sq (by norm_num)] at hs

/-- Isotope scaling `ω ∝ μ^{-1/2}`: predicted harmonic constant of D₂. -/
theorem D2_prediction :
    3111 < (4401.21 : ℝ) / Real.sqrt 2 ∧ (4401.21 : ℝ) / Real.sqrt 2 < 3113 := by
  obtain ⟨hs1, hs2⟩ := sqrt2_bounds
  have hp : 0 < Real.sqrt 2 := by positivity
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

/-- The three BO energy scales in cm⁻¹: `E_h √(m/M)` between 5121 and 5123
(stated squared) and `E_h (m/M)` between 119.5 and 119.6. -/
theorem scales :
    (5121 : ℝ) ^ 2 < Eh ^ 2 / mpme ∧ Eh ^ 2 / mpme < (5123 : ℝ) ^ 2 ∧
    (119.5 : ℝ) < Eh / mpme ∧ Eh / mpme < 119.6 := by
  unfold Eh mpme
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

end

end WikiPhysics.BornOppenheimer
