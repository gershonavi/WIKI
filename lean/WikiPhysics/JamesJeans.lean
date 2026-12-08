import WikiPhysics.Basic

/-!
# James Jeans — Rayleigh–Jeans at 4.08 GHz and the end of the steady state

* Experimental axiom: excess antenna temperature at 4080 MHz, 3.5 ± 1.0 K (Penzias & Wilson, ApJ 142, 419 (1965)).
* Theory: a 2.72548 K blackbody seen at 4.08 GHz has brightness temperature T·x/(eˣ − 1) with x = hν/kT ≈ 0.0718,
  i.e. ≈ 2.63 K — inside (we bound x/(eˣ − 1) between 1 − x and 1).
* Excluded: steady-state cosmology without a thermal background (0 K).
* Worked identities: Jeans dispersion ω² = c_s²k² − 4πGρ, mode counting 2·(1/8)·(4/3)π = π/3,
  the Jeans mass of a cloud core, the escape parameters of H and O at Earth's exobase.
-/

namespace WikiPhysics.JamesJeans

axiom Tant : ℝ
axiom Tant_measured : (pm 3.5 1.0).mem Tant

noncomputable def x408 : ℝ := h * 4.08e9 / (kB * 2.72548)

theorem x408_value : 0.0718 < x408 ∧ x408 < 0.0719 := by
  unfold x408 h kB; constructor <;> norm_num

/-- For 0 < x < 1 the Planck/RJ ratio x/(eˣ − 1) lies in [1 − x, 1); with x < 0.0719 this gives T_b ∈ (2.52, 2.73). -/
theorem cmb_within_error_bar : (pm 3.5 1.0).mem (2.72548 * (x408 / (Real.exp x408 - 1))) := by
  obtain ⟨hx1, hx2⟩ := x408_value
  have hpos : 0 < x408 := by linarith
  have e1 : x408 + 1 < Real.exp x408 := by
    have := Real.add_one_lt_exp (ne_of_gt hpos); linarith
  have hd : 0 < Real.exp x408 - 1 := by linarith
  have r_lt : x408 / (Real.exp x408 - 1) < 1 := by rw [div_lt_one hd]; linarith
  have r_pos : 0 < x408 / (Real.exp x408 - 1) := div_pos hpos hd
  have hneg : 1 - x408 ≤ Real.exp (-x408) := by have := Real.add_one_le_exp (-x408); linarith
  have hprod : Real.exp x408 * Real.exp (-x408) = 1 := by rw [← Real.exp_add]; simp
  have hep : 0 < Real.exp x408 := Real.exp_pos _
  have key : (1 - x408) * Real.exp x408 ≤ 1 := by nlinarith
  have r_ge : 1 - x408 ≤ x408 / (Real.exp x408 - 1) := by
    rw [le_div_iff₀ hd]; nlinarith
  constructor
  · change (3.5:ℝ) - 1.0 ≤ _; nlinarith
  · change _ ≤ (3.5:ℝ) + 1.0; nlinarith

theorem steady_state_excluded : ¬ (pm 3.5 1.0).mem 0 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

/-- Jeans: from ∂²ρ₁/∂t² = c²∇²ρ₁ + 4πGρ₀ρ₁ a plane wave gives −ω² = −c²k² + 4πGρ₀. -/
theorem jeans_dispersion (ω k cs G ρ : ℝ) (h : -ω ^ 2 = -cs ^ 2 * k ^ 2 + 4 * Real.pi * G * ρ) :
    ω ^ 2 = cs ^ 2 * k ^ 2 - 4 * Real.pi * G * ρ := by linarith

/-- Mode counting: 2 · (1/8) · (4/3)π = π/3, and d/dk (π k³/3) = π k². -/
theorem mode_count : (2 : ℝ) * (1 / 8) * (4 / 3) * Real.pi = Real.pi / 3 := by ring

/-- Escape parameters at 1000 K: (10.77/4.062)² ≈ 7.03 for H, (10.77/1.0156)² ≈ 112.5 for O. -/
theorem escape_parameters : (7.02 : ℝ) < (10.77 / 4.062) ^ 2 ∧ ((10.77 : ℝ) / 4.062) ^ 2 < 7.04 ∧
    (112.4 : ℝ) < (10.77 / 1.0156) ^ 2 ∧ ((10.77 : ℝ) / 1.0156) ^ 2 < 112.5 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Cloud core density 10¹⁰ m⁻³ × 2.33 × 1.6735575 × 10⁻²⁷ kg = 3.899 × 10⁻¹⁷ kg/m³. -/
theorem core_density : (3.89e-17 : ℝ) < 1e10 * 2.33 * 1.6735575e-27 ∧ (1e10 * 2.33 * 1.6735575e-27 : ℝ) < 3.90e-17 := by
  constructor <;> norm_num

end WikiPhysics.JamesJeans
