import WikiPhysics.Basic

/-!
# Karl Compton — critical potentials of mercury

* Experimental axiom: lowest electron-impact excitation threshold of mercury from a Franck–Hertz measurement
  extrapolated to zero order, 4.65 ± 0.03 V (Rapior, Sengstock & Baev, Am. J. Phys. 74, 423 (2006)).
* Theory: the 6s6p ³P₀ level, 37645.080 cm⁻¹ = 4.6674 eV — inside.
* Excluded: the textbook assignment to ³P₁ (4.8865 eV), ³P₂ (5.4606 eV) and ionization (10.4375 eV).
* Worked numbers: photoelectric stopping voltage on sodium, the Richardson constant.
-/

namespace WikiPhysics.KarlCompton

axiom Vth : ℝ
axiom Vth_measured : (pm 4.65 0.03).mem Vth

theorem p0_within_error_bar : (pm 4.65 0.03).mem (37645.080 * 1.2398420e-4) := by
  constructor <;> norm_num

theorem p1_excluded : ¬ (pm 4.65 0.03).mem (39412.300 * 1.2398420e-4) := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem p2_excluded : ¬ (pm 4.65 0.03).mem (44042.977 * 1.2398420e-4) := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem ionization_excluded : ¬ (pm 4.65 0.03).mem (84184.1 * 1.2398420e-4) := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

/-- 250 nm on sodium (W = 2.36 eV): 1239.842/250 − 2.36 ≈ 2.60 V; threshold 525.4 nm. -/
theorem photoelectric : (2.599 : ℝ) < 1239.842 / 250 - 2.36 ∧ (1239.842 / 250 - 2.36 : ℝ) < 2.600 ∧
    (525.3 : ℝ) < 1239.842 / 2.36 ∧ (1239.842 / 2.36 : ℝ) < 525.4 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Richardson constant 4π m e k²/h³ ≈ 1.2017 × 10⁶ A m⁻² K⁻² (with π ∈ (3.141592, 3.141593)). -/
theorem richardson : 1.2016e6 < 4 * Real.pi * 9.1093837139e-31 * 1.602176634e-19 * kB ^ 2 / h ^ 3 ∧
    4 * Real.pi * 9.1093837139e-31 * 1.602176634e-19 * kB ^ 2 / h ^ 3 < 1.2018e6 := by
  have p1 := Real.pi_gt_d6; have p2 := Real.pi_lt_d6
  unfold kB h
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith

end WikiPhysics.KarlCompton
