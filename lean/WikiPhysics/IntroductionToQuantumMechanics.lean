import WikiPhysics.Basic

/-!
# Introduction to quantum mechanics — the electron's magnetic anomaly

* Experimental axiom: the electron anomaly a_e = (g − 2)/2 = 0.00115965218059 ± 0.13 × 10⁻¹⁵
  (Fan, Myers, Sukra, Gabrielse, Phys. Rev. Lett. 130, 071801, 2023); the bar is the stated
  uncertainty.
* Theory: QED as a power series in x = α/π (α⁻¹ = 137.035999084):
  a = x/2 − 0.328478965 x² + 1.181241456 x³ + …
  Through third order it lies within a *theory* window of ± 10⁻¹⁰ around the measurement.
  The window is the size of the omitted terms (fourth order, about 5.6 × 10⁻¹¹, plus hadronic
  and weak contributions and the uncertainty of α); it is not the experimental bar.
* Excluded: Dirac's g = 2 (a = 0), Schwinger's first-order value α/2π, and the second-order
  value — each by the theory window as well.
* Worked numbers: photon energies at 300, 400 and 1000 nm, the photoelectric energy for
  sodium, and the CHSH bound 2√2 > 2.
-/

namespace WikiPhysics.IntroductionToQuantumMechanics

/-- The electron magnetic anomaly. -/
axiom ae : ℝ
axiom fan_2023 : (pm 0.00115965218059 0.00000000000000013).mem ae

/-- x = α/π. -/
noncomputable def xa : ℝ := 1 / 137.035999084 / Real.pi

theorem xa_bounds : (0.0023228194657717191262 : ℝ) < xa ∧ xa < 0.0023228194657717191263 := by
  have hp1 := Real.pi_gt_d20
  have hp2 := Real.pi_lt_d20
  have hpi := Real.pi_pos
  unfold xa
  constructor
  · rw [lt_div_iff₀ hpi]; nlinarith
  · rw [div_lt_iff₀ hpi]; nlinarith

/-- QED through third order. -/
noncomputable def qed3 (x : ℝ) : ℝ := x / 2 - 0.328478965 * x ^ 2 + 1.181241456 * x ^ 3

/-- QED through second order. -/
noncomputable def qed2 (x : ℝ) : ℝ := x / 2 - 0.328478965 * x ^ 2

/-- Theory window ± 10⁻¹⁰ around the measurement (see the module docstring). -/
def theoryWindow : Bar := pm 0.00115965218059 1e-10

theorem qed3_within_error_bar : theoryWindow.mem (qed3 xa) := by
  obtain ⟨h1, h2⟩ := xa_bounds
  have s1 : (0.0023228194657717191262 : ℝ) ^ 2 < xa ^ 2 := by nlinarith
  have s2 : xa ^ 2 < (0.0023228194657717191263 : ℝ) ^ 2 := by nlinarith
  have c1 : (0.0023228194657717191262 : ℝ) ^ 3 < xa ^ 3 := by nlinarith
  have c2 : xa ^ 3 < (0.0023228194657717191263 : ℝ) ^ 3 := by nlinarith
  unfold theoryWindow qed3
  constructor
  · change (0.00115965218059 : ℝ) - 1e-10 ≤ xa / 2 - 0.328478965 * xa ^ 2 + 1.181241456 * xa ^ 3
    norm_num at s1 s2 c1 c2 ⊢; linarith
  · change xa / 2 - 0.328478965 * xa ^ 2 + 1.181241456 * xa ^ 3 ≤ (0.00115965218059 : ℝ) + 1e-10
    norm_num at s1 s2 c1 c2 ⊢; linarith

theorem qed2_excluded : ¬ theoryWindow.mem (qed2 xa) := by
  obtain ⟨h1, h2⟩ := xa_bounds
  have s1 : (0.0023228194657717191262 : ℝ) ^ 2 < xa ^ 2 := by nlinarith
  rintro ⟨h, _⟩
  unfold qed2 at h
  change (0.00115965218059 : ℝ) - 1e-10 ≤ xa / 2 - 0.328478965 * xa ^ 2 at h
  norm_num at s1 h; linarith

theorem schwinger_excluded : ¬ theoryWindow.mem (xa / 2) := by
  obtain ⟨h1, _⟩ := xa_bounds
  rintro ⟨_, h⟩
  change xa / 2 ≤ (0.00115965218059 : ℝ) + 1e-10 at h
  linarith

theorem dirac_excluded : ¬ theoryWindow.mem (0 : ℝ) := by
  rintro ⟨h, _⟩
  change (0.00115965218059 : ℝ) - 1e-10 ≤ 0 at h
  norm_num at h

/-- The measured anomaly agrees with third-order QED to better than 1.1 × 10⁻¹⁰. -/
theorem measured_close_to_qed3 : |ae - qed3 xa| < 1.1e-10 := by
  obtain ⟨m1, m2⟩ := fan_2023
  change (0.00115965218059 : ℝ) - 0.00000000000000013 ≤ ae at m1
  change ae ≤ (0.00115965218059 : ℝ) + 0.00000000000000013 at m2
  obtain ⟨t1, t2⟩ := qed3_within_error_bar
  change (0.00115965218059 : ℝ) - 1e-10 ≤ qed3 xa at t1
  change qed3 xa ≤ (0.00115965218059 : ℝ) + 1e-10 at t2
  rw [abs_lt]; constructor <;> linarith

/-- Photon energies hc/λ with hc = 1239.84198 eV·nm. -/
theorem photon_energies :
    (1239.84198 : ℚ) / 300 = 4.1328066 ∧ (1239.84198 : ℚ) / 400 = 3.09960495 ∧
    (1239.84198 : ℚ) / 1000 = 1.23984198 := by norm_num

/-- Photoelectric effect: 400 nm light on sodium (work function 2.28 eV) gives electrons of
at most 0.82 eV. -/
theorem sodium_photoelectric : (0.81 : ℚ) < 1239.84198 / 400 - 2.28 ∧ (1239.84198 : ℚ) / 400 - 2.28 < 0.83 := by
  constructor <;> norm_num

/-- Bell–CHSH: the quantum value 2√2 exceeds the local bound 2. -/
theorem chsh : (2 : ℝ) < 2 * Real.sqrt 2 := by
  have : (1 : ℝ) < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

end WikiPhysics.IntroductionToQuantumMechanics
