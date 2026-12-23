import WikiPhysics.Basic

/-!
# Accelerating expansion of the universe — when the acceleration began

* Experimental axiom: matter density parameter from Planck 2018 (TT,TE,EE+lowE+lensing):
  Ω_m = 0.3153 ± 0.0073.
* Model: flat ΛCDM today, Ω_Λ = 1 − Ω_m, radiation neglected. The acceleration equation gives
  ä ∝ −(ρ_m − 2ρ_Λ), so the expansion accelerates once ρ_Λ > ρ_m/2, i.e. for
  (1+z)³ < 2Ω_Λ/Ω_m; and the present deceleration parameter is q₀ = Ω_m/2 − Ω_Λ = 3Ω_m/2 − 1.
* Within: for every Ω_m in the bar, 1.6³ ≤ 2(1 − Ω_m)/Ω_m ≤ 1.66³, so the acceleration began at
  a redshift between 0.60 and 0.66; and q₀ lies in [−0.539, −0.516], negative. These propagate the
  Planck bar through the flat-ΛCDM formulas; they assume the model rather than test it.
* Excluded: the Einstein–de Sitter universe Ω_m = 1 (q₀ = +½) and Ω_m = 0.2, the open model
  Riess et al. compared against in 1998.
* Calculations: matter–Λ equality at (1+z)³ = Ω_Λ/Ω_m (between 1.28³ and 1.32³ for the bar, so
  z_eq ≈ 0.28–0.31: acceleration starts before dark energy dominates); doubling the scale factor
  divides the matter density by 8; dH/dt = −H²(1 + q) (algebra).
-/

namespace WikiPhysics.AcceleratingExpansion

axiom omegaM : ℝ
axiom planck2018 : (pm 0.3153 0.0073).mem omegaM

theorem onset_within_error_bar (m : ℝ) (hm : (pm 0.3153 0.0073).mem m) :
    (1.6 : ℝ) ^ 3 ≤ 2 * (1 - m) / m ∧ 2 * (1 - m) / m ≤ (1.66 : ℝ) ^ 3 := by
  unfold pm Bar.mem at hm; obtain ⟨h1, h2⟩ := hm
  have hpos : 0 < m := by linarith
  constructor
  · rw [le_div_iff₀ hpos]; nlinarith
  · rw [div_le_iff₀ hpos]; nlinarith

theorem q0_within_error_bar (m : ℝ) (hm : (pm 0.3153 0.0073).mem m) :
    -0.539 ≤ 3 * m / 2 - 1 ∧ 3 * m / 2 - 1 ≤ -0.516 := by
  unfold pm Bar.mem at hm; obtain ⟨h1, h2⟩ := hm; constructor <;> linarith

theorem accelerating_now : 3 * omegaM / 2 - 1 < 0 := by
  have := (q0_within_error_bar omegaM planck2018).2; linarith

theorem einstein_de_sitter_excluded : ¬ (pm 0.3153 0.0073).mem (1 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨_, h⟩; norm_num at h

theorem open_02_excluded : ¬ (pm 0.3153 0.0073).mem (0.2 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨h, _⟩; norm_num at h

theorem equality_redshift (m : ℝ) (hm : (pm 0.3153 0.0073).mem m) :
    (1.28 : ℝ) ^ 3 ≤ (1 - m) / m ∧ (1 - m) / m ≤ (1.32 : ℝ) ^ 3 := by
  unfold pm Bar.mem at hm; obtain ⟨h1, h2⟩ := hm
  have hpos : 0 < m := by linarith
  constructor
  · rw [le_div_iff₀ hpos]; nlinarith
  · rw [div_le_iff₀ hpos]; nlinarith

theorem matter_dilution : (1 : ℝ) / 2 ^ 3 = 1 / 8 := by norm_num

/-- With H = ȧ/a and q = −äa/ȧ²: (äa − ȧ²)/a² = −H²(1 + q). -/
theorem hubble_derivative (a ad add : ℝ) (ha : a ≠ 0) (had : ad ≠ 0) :
    (add * a - ad ^ 2) / a ^ 2 = -(ad / a) ^ 2 * (1 + -(add * a / ad ^ 2)) := by
  field_simp <;> ring

end WikiPhysics.AcceleratingExpansion
