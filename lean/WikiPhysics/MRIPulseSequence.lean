import WikiPhysics.Basic

/-!
# MRI pulse sequence (רצף פולסים ב-MRI)

* Larmor frequency f = (γ/2π)B with γ/2π = 42.577 MHz/T: 63.87 MHz at 1.5 T, 127.73 MHz at 3 T.
* Spin echo: phase Δω·τ before the 180° pulse becomes −Δω·τ, and after another τ it is zero —
  for every off-resonance Δω.
* Spin-echo signal S = PD(1 − e^{−TR/T1})e^{−TE/T2}.
* Inversion recovery: M_z = M₀(1 − 2e^{−TI/T1}) vanishes at TI = T1 ln 2; fat (T1 = 260 ms at 1.5 T)
  is nulled at TI ≈ 180 ms (STIR).
* Ernst angle: d/dα [sin α (1 − E)/(1 − E cos α)] ∝ cos α − E, so cos α_E = E = e^{−TR/T1}.
* Fat–water shift 3.5 ppm: about 224 Hz at 1.5 T, opposed phase at TE ≈ 2.2 ms.
* Water protons are shielded: γ'_p/2π (in water, CODATA 2018) = 42.57638474(46) MHz/T; the bare
  proton value 42.57747852 MHz/T is excluded by about 26 ppm (the origin of chemical shift).
-/

namespace WikiPhysics.MRIPulseSequence

open Real

theorem larmor_1p5T : (42.577478 : ℝ) * 1.5 = 63.866217 := by norm_num
theorem larmor_3T : (42.577478 : ℝ) * 3 = 127.732434 := by norm_num

theorem echo_refocus (Δω τ : ℝ) : -(Δω * τ) + Δω * τ = 0 := by ring

theorem inversion_null (T1 : ℝ) (h : T1 ≠ 0) : 1 - 2 * exp (-(T1 * log 2) / T1) = 0 := by
  have : -(T1 * log 2) / T1 = -log 2 := by field_simp
  rw [this, Real.exp_neg, Real.exp_log (by norm_num)]; norm_num

theorem stir_fat : 180 < (260 : ℝ) * log 2 ∧ (260 : ℝ) * log 2 < 181 := by
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  constructor <;> norm_num at h1 h2 ⊢ <;> linarith

theorem ernst_stationary (a E : ℝ) :
    cos a * (1 - E * cos a) - sin a * (E * sin a) = cos a - E := by
  have := sin_sq_add_cos_sq a
  linear_combination (-E) * this

theorem fat_water_shift : (3.5e-6 : ℝ) * 63.866217e6 = 223.5317595 := by norm_num

theorem opposed_phase_TE : 2.23e-3 < 1 / (2 * (223.5 : ℝ)) ∧ 1 / (2 * (223.5 : ℝ)) < 2.24e-3 := by
  constructor <;> norm_num

/-- e^{−3} < 0.05: free water (D = 3 × 10⁻³ mm²/s) keeps under 5 % of its signal at b = 1000. -/
theorem free_water_b1000 : exp (-3) < 0.05 := by
  have : (20 : ℝ) < exp 3 := by
    have := Real.add_one_le_exp 3
    have h2 : exp 3 = exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    have h3 := Real.exp_one_gt_d9
    have h4 : (2.7182818283 : ℝ) ^ 3 < exp 1 ^ 3 := pow_lt_pow_left₀ h3 (by norm_num) (by norm_num)
    rw [h2]; norm_num at h4 ⊢; linarith
  rw [Real.exp_neg]
  rw [inv_lt_comm₀ (Real.exp_pos 3) (by norm_num)]
  norm_num; linarith

/-! ## Shielded proton gyromagnetic ratio -/

axiom gamma_shielded : ℝ
axiom gamma_shielded_bar : (pm 42.57638474 0.00000046).mem gamma_shielded

theorem bare_proton_excluded : ¬ (pm 42.57638474 0.00000046).mem 42.57747852 := by
  unfold Bar.mem pm; norm_num

theorem shielding_ppm : (25e-6 : ℝ) * 42.57747852 < 42.57747852 - 42.57638474 ∧
    (42.57747852 : ℝ) - 42.57638474 < 26e-6 * 42.57747852 := by
  constructor <;> norm_num

end WikiPhysics.MRIPulseSequence
