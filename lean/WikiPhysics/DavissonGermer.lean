import WikiPhysics.Basic

/-!
# ניסוי דייוויסון–גרמר (Davisson–Germer experiment)

Experiment (axiom): at 54 V the diffraction peak is at θ = 50°, and the row spacing of the
nickel surface is d = 2.15 Å, so λ = d sin θ ≈ 1.65 Å. The angle is quoted to the nearest
degree; θ = 50° ± 1° gives λ between 1.623 Å and 1.671 Å, so the error bar is ±0.025 Å.

Theory: de Broglie, λ = h / p with p = √(2 m_e e V).

Result: the de Broglie wavelength lies inside the experimental error bar.
-/

namespace WikiPhysics.DavissonGermer
open WikiPhysics

/-- Accelerating voltage, V. -/
def V : ℝ := 54

/-- Wavelength read off the diffraction peak, m. -/
axiom lam_exp : ℝ
/-- λ = 1.65 ± 0.025 Å. -/
axiom lam_exp_bar : (pm 1.65e-10 0.025e-10).mem lam_exp

/-- de Broglie wavelength of an electron accelerated through `V`. -/
noncomputable def lam_theory : ℝ := h / Real.sqrt (2 * m_e * e * V)

lemma lam_theory_pos : 0 < lam_theory := by
  have := m_e_pos
  unfold lam_theory h e V
  positivity

lemma lam_theory_sq : lam_theory ^ 2 = h ^ 2 / (2 * m_e * e * V) := by
  have hm := m_e_pos
  have hpos : 0 ≤ 2 * m_e * e * V := by unfold e V; positivity
  rw [lam_theory, div_pow, Real.sq_sqrt hpos]

/-- The theory derives the measurement: 1.625 Å ≤ λ_dB ≤ 1.675 Å (it is ≈ 1.669 Å). -/
theorem lam_theory_within_error_bar : (pm 1.65e-10 0.025e-10).mem lam_theory := by
  obtain ⟨hlo, hhi⟩ := m_e_bar
  have hp := lam_theory_pos
  have upper : lam_theory ^ 2 < (1.675e-10) ^ 2 := by
    have h1 : lam_theory ^ 2 ≤ h ^ 2 / (2 * 9.1093837111e-31 * e * V) := by
      rw [lam_theory_sq]; unfold h e V; gcongr
    have h2 : h ^ 2 / (2 * 9.1093837111e-31 * e * V) < (1.675e-10) ^ 2 := by
      unfold h e V; norm_num
    linarith
  have lower : (1.625e-10) ^ 2 < lam_theory ^ 2 := by
    have h1 : h ^ 2 / (2 * 9.1093837167e-31 * e * V) ≤ lam_theory ^ 2 := by
      rw [lam_theory_sq]; unfold h e V; gcongr
    have h2 : (1.625e-10) ^ 2 < h ^ 2 / (2 * 9.1093837167e-31 * e * V) := by
      unfold h e V; norm_num
    linarith
  constructor
  · norm_num
    nlinarith [hp]
  · norm_num
    nlinarith [hp]

/-- Theory and experiment differ by at most 0.05 Å. -/
theorem theory_vs_experiment : |lam_theory - lam_exp| ≤ 0.05e-10 := by
  obtain ⟨a1, a2⟩ := lam_theory_within_error_bar
  obtain ⟨b1, b2⟩ := lam_exp_bar
  rw [abs_le]
  constructor <;> linarith

/-- The surface-grating condition and Bragg's law agree: planes tilted by θ/2 with spacing
d' = d sin(θ/2), glancing angle φ = π/2 − θ/2, give 2 d' sin φ = d sin θ. -/
theorem bragg_equals_grating (d θ : ℝ) :
    2 * (d * Real.sin (θ / 2)) * Real.sin (Real.pi / 2 - θ / 2) = d * Real.sin θ := by
  rw [Real.sin_pi_div_two_sub]
  have h2 := Real.sin_two_mul (θ / 2)
  rw [show 2 * (θ / 2) = θ by ring] at h2
  rw [h2]
  ring

end WikiPhysics.DavissonGermer
