import WikiPhysics.Basic

/-!
# Oskar Klein — how large may the fifth dimension be?

* Experimental axiom: short-range test of Newton's 1/r² law (Lee, Adelberger, Cook, Fleischer & Heckel,
  Phys. Rev. Lett. 124, 101101 (2020)); for one extra dimension the PDG quotes R < 30 μm (95 % CL):
  R ∈ [0, 30 × 10⁻⁶] m.
* Theory: Klein's compactification radius from charge quantization, R = √(16π/α) ℓ_P = 1.34 × 10⁻³³ m — inside.
* Excluded: two large extra dimensions at M* = 1 TeV (R = 150 μm × 4² = 2.4 mm, using Hoyle et al.'s
  150 μm ↔ 4.0 TeV and R ∝ 1/M*²).
* Worked identities: Klein–Gordon plane-wave dispersion, the pion Compton wavelength, the Thomson limit
  ∫(1 + cos²θ) dΩ = 16π/3, the Klein–Nishina attenuation of ⁶⁰Co γ-rays in water.
-/

namespace WikiPhysics.OskarKlein

axiom Rmax : ℝ
axiom Rmax_bound : (⟨0, 30e-6⟩ : Bar).mem Rmax

noncomputable def kleinRadius : ℝ := Real.sqrt (16 * Real.pi / 7.2973525643e-3) * 1.616255e-35

theorem klein_radius_value : 1.34e-33 < kleinRadius ∧ kleinRadius < 1.35e-33 := by
  have p1 := Real.pi_gt_d6; have p2 := Real.pi_lt_d6
  unfold kleinRadius
  have hlo : (82.97 : ℝ) < Real.sqrt (16 * Real.pi / 7.2973525643e-3) := by
    apply Real.lt_sqrt_of_sq_lt
    rw [lt_div_iff₀ (by norm_num)]; nlinarith
  have hhi : Real.sqrt (16 * Real.pi / 7.2973525643e-3) < 83.5 := by
    rw [Real.sqrt_lt' (by norm_num), div_lt_iff₀ (by norm_num)]; nlinarith
  constructor <;> nlinarith

theorem klein_within_bound : (⟨0, 30e-6⟩ : Bar).mem kleinRadius := by
  obtain ⟨h1, h2⟩ := klein_radius_value
  constructor
  · change (0:ℝ) ≤ _; linarith
  · change _ ≤ (30e-6:ℝ); linarith

theorem add_two_dimensions_excluded : ¬ (⟨0, 30e-6⟩ : Bar).mem (150e-6 * (4.0 / 1.0) ^ 2) := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

/-- Klein–Gordon: for φ = e^{i(kx − ωt)} the equation gives ω²/c² = k² + (mc/ħ)². -/
theorem dispersion (ω k c μ : ℝ) (hc : c ≠ 0) (h : ω ^ 2 / c ^ 2 - k ^ 2 - μ ^ 2 = 0) :
    ω ^ 2 = c ^ 2 * (k ^ 2 + μ ^ 2) := by
  field_simp at h; linarith

/-- Pion Compton wavelength ħc/(m_π c²) = 197.327/139.57 fm. -/
theorem pion_range : (1.413 : ℝ) < 197.327 / 139.57 ∧ (197.327 : ℝ) / 139.57 < 1.414 := by
  constructor <;> norm_num

/-- Thomson limit: ∫₋₁¹ (1 + u²) du = 8/3, so σ_T = (r_e²/2) · 2π · 8/3 = 8π r_e²/3. -/
theorem thomson_integral : ((1 : ℝ) + 1 ^ 3 / 3) - ((-1) + (-1) ^ 3 / 3) = 8 / 3 ∧
    ∀ r : ℝ, r ^ 2 / 2 * (2 * Real.pi * (8 / 3)) = 8 * Real.pi / 3 * r ^ 2 := by
  refine ⟨by norm_num, fun r => by ring⟩

/-- Water: n_e = 10 N_A/18.015 per cm³; with σ = 0.1826 b the attenuation is 0.061 cm⁻¹. -/
theorem water_attenuation : (0.0610 : ℝ) < 10 * 6.02214076e23 / 18.015 * 0.1826e-24 ∧
    (10 * 6.02214076e23 / 18.015 * 0.1826e-24 : ℝ) < 0.0611 := by
  constructor <;> norm_num

end WikiPhysics.OskarKlein
