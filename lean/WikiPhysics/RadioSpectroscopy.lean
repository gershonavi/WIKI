import WikiPhysics.Basic

/-!
# Radio spectroscopy (ספקטרוסקופיית רדיו)

* **Experimental axiom.** The hydrogen ground-state hyperfine frequency (hydrogen maser):
  ν_H = 1 420 405 751.768 Hz; we give it a bar of ±0.001 Hz (the published uncertainty is
  of this order; the check below is insensitive to it).
* **Theory.** The Fermi contact formula `ν_F = (8/3) α² g_p (m_e/m_p) cR∞`, with the
  anomalous-moment factor `(1 + a_e)` and the reduced-mass factor `(1 + m_e/m_p)⁻³`.
  The constants α, g_p, m_e/m_p, a_e and cR∞ are entered as CODATA 2018/2022 numerals
  (their relative uncertainties, below 10⁻⁹, are irrelevant at the 10⁻⁴ level of the check).
  `fermi_within_1e4` proves the corrected formula agrees with the measurement to better than
  one part in 10⁴ (the actual residual, 56 ppm, is QED and proton-structure effects);
  `bare_fermi_outside` proves the uncorrected formula misses by more than 5 × 10⁻⁴.
* **Arithmetic.** The EPR resonance at g = 2.0023, B = 0.35 T lies between 9.80 and 9.82 GHz.
-/

namespace WikiPhysics.RadioSpectroscopy

axiom nu_H : ℝ
axiom nu_H_bar : (pm 1420405751.768 0.001).mem nu_H

noncomputable def nu_Fermi_bare : ℝ :=
  8 / 3 * (7.2973525643e-3) ^ 2 * 5.5856946893 * 5.446170214889e-4 * 3.2898419602500e15

noncomputable def nu_Fermi : ℝ :=
  nu_Fermi_bare * (1 + 1.15965218059e-3) / (1 + 5.446170214889e-4) ^ 3

theorem fermi_within_1e4 : 0.9999 * nu_H < nu_Fermi ∧ nu_Fermi < 1.0001 * nu_H := by
  obtain ⟨h1, h2⟩ := nu_H_bar
  simp only [pm] at h1 h2
  unfold nu_Fermi nu_Fermi_bare
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith

theorem bare_fermi_outside : 1.0005 * nu_H < nu_Fermi_bare := by
  obtain ⟨h1, h2⟩ := nu_H_bar
  simp only [pm] at h1 h2
  unfold nu_Fermi_bare
  nlinarith

theorem epr_x_band :
    (9.80e9:ℝ) < 2.0023 * 9.2740100783e-24 * 0.35 / 6.62607015e-34 ∧
    (2.0023:ℝ) * 9.2740100783e-24 * 0.35 / 6.62607015e-34 < 9.82e9 := by
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

end WikiPhysics.RadioSpectroscopy
