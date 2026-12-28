import Mathlib

/-!
# Pole — קוטב (אנליזה מרוכבת)

* `blows_up`: ‖1/zⁿ‖ exceeds M as soon as 0 < ‖z‖ and M ‖z‖ⁿ < 1, whatever the direction.
* `simple_pole_integral`: ∮ dz/(z−c) = 2πi; `double_pole_integral`: ∮ dz/(z−c)² = 0.
* `partial_fractions`; `residue_double`: the derivative of 1/(z+i)² at i is 1/(4i), by the formula −2/(2i)³.
* `oscillator_poles`: s = −γ ± iw with w² = ω₀² − γ² are the zeros of s² + 2γs + ω₀²; `resonance_curve`: |1/(x + iG/2)|² = 1/(x² + G²/4), and half of the maximum at x = G/2.
* `count_zeros_poles`: the example 5 = 1 + 4.
* `gamma_step`: Γ(z) z = Γ(z+1).

Pure mathematics; no experimental axiom (the Z width in the article is an illustration). **Not checked:** the residue theorem, the argument principle, Riemann–Roch.
-/

namespace WikiPhysics.PoleComplex

noncomputable section

theorem blows_up (z : ℂ) (n : ℕ) (M : ℝ) (hz : 0 < ‖z‖) (h : M * ‖z‖ ^ n < 1) : M < ‖1 / z ^ n‖ := by
  rw [norm_div, norm_one, norm_pow, lt_div_iff₀ (pow_pos hz n)]
  exact h

theorem simple_pole_integral (c : ℂ) (R : ℝ) (hR : R ≠ 0) : (∮ z in C(c, R), (z - c)⁻¹) = 2 * Real.pi * Complex.I :=
  circleIntegral.integral_sub_center_inv c hR

theorem double_pole_integral (c : ℂ) (R : ℝ) : (∮ z in C(c, R), (z - c) ^ (-2 : ℤ)) = 0 :=
  circleIntegral.integral_sub_zpow_of_ne (by norm_num) c c R

theorem partial_fractions (z : ℂ) (h1 : z - 1 ≠ 0) (h2 : z + 2 ≠ 0) : z / ((z - 1) * (z + 2)) = 1 / 3 / (z - 1) + 2 / 3 / (z + 2) := by
  rw [div_add_div _ _ h1 h2, div_eq_div_iff (mul_ne_zero h1 h2) (mul_ne_zero h1 h2)]
  ring

theorem residue_double : -2 / (2 * Complex.I) ^ 3 = 1 / (4 * Complex.I) := by
  have hI := Complex.I_ne_zero
  have h3 : (2 * Complex.I) ^ 3 = -(8 * Complex.I) := by
    have : (2 * Complex.I) ^ 3 = 8 * (Complex.I ^ 2 * Complex.I) := by ring
    rw [this, Complex.I_sq]; ring
  rw [h3, div_eq_div_iff (neg_ne_zero.mpr (mul_ne_zero (by norm_num) hI)) (mul_ne_zero (by norm_num) hI)]
  ring

theorem oscillator_poles (g w w0 : ℝ) (h : w ^ 2 = w0 ^ 2 - g ^ 2) :
    (-(g : ℂ) + Complex.I * w) ^ 2 + 2 * g * (-(g : ℂ) + Complex.I * w) + w0 ^ 2 = 0 := by
  have h' : (w : ℂ) ^ 2 = (w0 : ℂ) ^ 2 - (g : ℂ) ^ 2 := by exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) h
  linear_combination (w : ℂ) ^ 2 * Complex.I_sq - h'

theorem resonance_curve (x G : ℝ) : Complex.normSq ((x : ℂ) + Complex.I * (G / 2)) = x ^ 2 + G ^ 2 / 4 := by
  have : ((x : ℂ) + Complex.I * (G / 2)) = ⟨x, G / 2⟩ := by
    apply Complex.ext <;> simp
  rw [this, Complex.normSq_mk]; ring

theorem half_maximum (G : ℝ) (hG : G ≠ 0) : 1 / ((G / 2) ^ 2 + G ^ 2 / 4) = 1 / (0 ^ 2 + G ^ 2 / 4) / 2 := by
  first | (field_simp; done) | (field_simp; ring1) | (field_simp; norm_num)

theorem count_zeros_poles : (2 + 3 : ℕ) = 1 + 4 := by norm_num

theorem gamma_step (z : ℂ) (hz : z ≠ 0) : Complex.Gamma (z + 1) = z * Complex.Gamma z := Complex.Gamma_add_one z hz

end

end WikiPhysics.PoleComplex
