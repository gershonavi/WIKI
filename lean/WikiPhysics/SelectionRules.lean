import WikiPhysics.Basic

/-!
# Selection rules — כללי ברירה

* `odd_integral`: the integral of an odd function over a symmetric interval vanishes (the parity rule in one dimension).
* `s_to_p`, `p_to_p`: ∫ P₀ u P₁ = 2/3, ∫ P₁ u P₁ = 0; `legendre_step`: u P₁ = (2/3)P₂ + (1/3)P₀.
* `azimuthal`: sin(2πn)/n and (cos(2πn) − 1)/n vanish for integer n (the values of the φ integral).
* `rotor_lines`; `methane_T2`, `methane_E`, `methane_A1`: averages of characters.
* `triangle_zero`: J = 0 → 0 cannot satisfy λ ≤ J_i + J_f with λ ≥ 1.

**Experimental axioms** (published uncertainties)
* CO lines J = 1←0: 115271.204(5) MHz, J = 2←1: 230537.974(30) MHz (NIST spectral tables, J. Phys. Chem. Ref. Data).
  `co_ratio`: ratio between 1.99995 and 1.99997; `delta_J_two_excluded`: far from the 5/3 that a rule ΔJ = 2 would give; the ratio is not exactly 2 (centrifugal stretching).
* lifetime of helium 2³S₁: 7870(510) s (Hodgman et al., PRL 103 (2009) 053002). `helium_theory_within_error_bar`: the calculated 7860 s lies inside.

**Not checked:** the golden rule, spherical harmonics for m ≠ 0, multipole rates.
-/

namespace WikiPhysics.SelectionRules

noncomputable section

theorem odd_integral (f : ℝ → ℝ) (a : ℝ) (h : ∀ x, f (-x) = -f x) : ∫ x in (-a)..a, f x = 0 := by
  have h1 : ∫ x in (-a)..a, f (-x) = ∫ x in (-a)..a, f x := by
    rw [intervalIntegral.integral_comp_neg]; simp
  have h2 : ∫ x in (-a)..a, f (-x) = -∫ x in (-a)..a, f x := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr (fun x _ => h x)
  linarith

theorem s_to_p : ∫ u in (-1 : ℝ)..1, u ^ 2 = 2 / 3 := by
  rw [integral_pow]; norm_num

theorem p_to_p : ∫ u in (-1 : ℝ)..1, u ^ 3 = 0 := by
  rw [integral_pow]; norm_num

theorem legendre_step (u : ℝ) : u * u = 2 / 3 * (1 / 2 * (3 * u ^ 2 - 1)) + 1 / 3 * 1 := by ring

theorem azimuthal (n : ℤ) : Real.sin (n * (2 * Real.pi)) / n = 0 ∧ (Real.cos (n * (2 * Real.pi)) - 1) / n = 0 := by
  have h1 : Real.cos (n * (2 * Real.pi)) = 1 := Real.cos_int_mul_two_pi n
  have h2 : Real.sin (n * (2 * Real.pi)) = 0 := by
    have : (n : ℝ) * (2 * Real.pi) = ((2 * n : ℤ) : ℝ) * Real.pi := by push_cast; ring
    rw [this]; exact Real.sin_int_mul_pi _
  rw [h1, h2]; simp

theorem rotor_lines (B J : ℝ) : B * ((J + 1) * (J + 2)) - B * (J * (J + 1)) = 2 * B * (J + 1) := by ring

theorem methane_T2 : (1 * (3 * 3) + 8 * (0 * 0) + 3 * ((-1) * (-1)) + 6 * ((-1) * (-1)) + 6 * (1 * 1) : ℚ) / 24 = 1 := by norm_num
theorem methane_E : (1 * (2 * 3) + 8 * ((-1) * 0) + 3 * (2 * (-1)) + 6 * (0 * (-1)) + 6 * (0 * 1) : ℚ) / 24 = 0 := by norm_num
theorem methane_A1 : (1 * (1 * 3) + 8 * (1 * 0) + 3 * (1 * (-1)) + 6 * (1 * (-1)) + 6 * (1 * 1) : ℚ) / 24 = 0 := by norm_num

theorem triangle_zero (l : ℕ) (h1 : 1 ≤ l) (h2 : l ≤ 0 + 0) : False := by omega

axiom nu1 : ℝ
axiom nu2 : ℝ
/-- MHz -/
axiom nu1_bar : (pm 115271.204 0.005).mem nu1
axiom nu2_bar : (pm 230537.974 0.030).mem nu2

theorem co_ratio : (1.99995 : ℝ) < nu2 / nu1 ∧ nu2 / nu1 < (1.99997 : ℝ) := by
  obtain ⟨a, b⟩ := nu1_bar
  obtain ⟨p, q⟩ := nu2_bar
  have a' : (115271.199 : ℝ) ≤ nu1 := le_trans (by norm_num) a
  have b' : nu1 ≤ (115271.209 : ℝ) := le_trans b (by norm_num)
  have p' : (230537.944 : ℝ) ≤ nu2 := le_trans (by norm_num) p
  have q' : nu2 ≤ (230538.004 : ℝ) := le_trans q (by norm_num)
  have h0 : (0 : ℝ) < nu1 := by linarith
  constructor
  · rw [lt_div_iff₀ h0]; linarith
  · rw [div_lt_iff₀ h0]; linarith

theorem delta_J_two_excluded : (10 / 6 : ℝ) < nu2 / nu1 := lt_trans (by norm_num) co_ratio.1

axiom tau_He : ℝ
/-- s -/
axiom tau_He_bar : (pm 7870 510).mem tau_He

theorem helium_theory_within_error_bar : (pm 7870 510).mem 7860 := by constructor <;> norm_num

theorem forbidden_is_slow : (4e12 : ℝ) < tau_He / 1.6e-9 := by
  obtain ⟨a, _⟩ := tau_He_bar
  have a' : (7360 : ℝ) ≤ tau_He := le_trans (by norm_num) a
  rw [lt_div_iff₀ (by norm_num)]
  linarith

end

end WikiPhysics.SelectionRules
