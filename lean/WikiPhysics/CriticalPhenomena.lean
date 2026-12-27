import WikiPhysics.Basic

/-!
# Critical phenomena — תופעות קריטיות

**Experimental axiom (published bar).** `alphaHe`: the specific-heat exponent at the λ-transition of ⁴He measured
in space, −0.0127 ± 0.0003 (Lipa et al. 2003).
**Theoretical input with a published bar.** `nuXY` = 0.67175 ± 0.00010 (conformal bootstrap, O(2) class).

* `lambda_point_outside_error_bar`: hyperscaling α = 2 − 3ν gives a value more than 0.0019 below every measured value
  in the bar. This is a real, still open disagreement; the theorem records it.
* `same_sign`: both are negative and smaller than 0.016 in size.

Exact statements:
* `bond_mean`: ⟨τ⟩ = (eᴷ − e⁻ᴷ)/(eᴷ + e⁻ᴷ) = tanh K; `onsager_point`: sinh(ln(1+√2)) = 1;
* `landau_beta`, `landau_gamma_above`, `landau_gamma_below`, `landau_delta`: Landau theory;
* `scaling_rushbrooke`, `scaling_josephson`, `scaling_widom`, `scaling_fisher`: the scaling relations from (d, y_t, y_h);
* `ising2_check`: the 2D Ising exponents satisfy all four; `ising3`: α, γ, β, δ from ν and η in 3D;
* `ginzburg_exponent`.
**Not checked:** Onsager's solution, the renormalisation group, and the values of ν and η themselves.
-/

namespace WikiPhysics.CriticalPhenomena

open Real

noncomputable section

axiom alphaHe : ℝ
axiom alphaHe_bar : (pm (-0.0127) 0.0003).mem alphaHe
axiom nuXY : ℝ
axiom nuXY_bar : (pm 0.67175 0.00010).mem nuXY

theorem lambda_point_outside_error_bar : 2 - 3 * nuXY < alphaHe - 0.0019 := by
  obtain ⟨a, b⟩ := alphaHe_bar
  obtain ⟨c, d⟩ := nuXY_bar
  linarith

theorem same_sign : alphaHe < 0 ∧ 2 - 3 * nuXY < 0 ∧ -0.016 < 2 - 3 * nuXY := by
  obtain ⟨a, b⟩ := alphaHe_bar
  obtain ⟨c, d⟩ := nuXY_bar
  refine ⟨by linarith, by linarith, by linarith⟩

/-! ## Exact models -/

theorem bond_mean (K : ℝ) :
    (Real.exp K - Real.exp (-K)) / (Real.exp K + Real.exp (-K)) = Real.tanh K := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, div_div_div_cancel_right₀ two_ne_zero]

/-- `sinh (ln (1 + √2)) = 1`, so `2K_c = ln (1 + √2)`. -/
theorem onsager_point : Real.sinh (Real.log (1 + Real.sqrt 2)) = 1 := by
  have q : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have s : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hp : 0 < 1 + Real.sqrt 2 := by linarith
  have inv : (1 + Real.sqrt 2)⁻¹ = Real.sqrt 2 - 1 := by
    apply inv_eq_of_mul_eq_one_right
    linear_combination q
  rw [Real.sinh_eq, Real.exp_neg, Real.exp_log hp, inv]
  ring

/-! ## Landau theory: `a t M + b M³ = h` -/

theorem landau_beta (a b t M : ℝ) (hb : b ≠ 0) (hM : M ≠ 0) (h : a * t * M + b * M ^ 3 = 0) :
    M ^ 2 = -(a * t) / b := by
  have : M * (a * t + b * M ^ 2) = 0 := by linear_combination h
  rcases mul_eq_zero.mp this with h1 | h1
  · exact absurd h1 hM
  · rw [eq_div_iff hb]; linear_combination h1

theorem landau_gamma_above (a t χ : ℝ) (h : (a * t + 3 * 0) * χ = 1) (ht : a * t ≠ 0) : χ = 1 / (a * t) := by
  rw [eq_div_iff ht]; linear_combination h

theorem landau_gamma_below (a b t M χ : ℝ) (hM : b * M ^ 2 = -(a * t))
    (h : (a * t + 3 * (b * M ^ 2)) * χ = 1) (ht : a * t ≠ 0) : χ = 1 / (2 * -(a * t)) := by
  have h2 : 2 * -(a * t) ≠ 0 := by
    intro hc; apply ht; linarith
  rw [eq_div_iff h2]; rw [hM] at h; linear_combination h

theorem landau_delta (b M h : ℝ) (e : 0 * M + b * M ^ 3 = h) : h = b * M ^ 3 := by linarith

theorem ginzburg_exponent (d : ℝ) : (-1 + d / 2) - 1 = (d - 4) / 2 := by ring

/-! ## Scaling relations -/

theorem scaling_rushbrooke (d yt yh : ℝ) (h : yt ≠ 0) :
    (2 - d / yt) + 2 * ((d - yh) / yt) + (2 * yh - d) / yt = 2 := by ring

theorem scaling_josephson (d yt : ℝ) : 2 - (2 - d / yt) = d * (1 / yt) := by ring

/-- δ = y_h/(d − y_h). -/
theorem scaling_widom (d yt yh : ℝ) (h : yt ≠ 0) (h2 : d - yh ≠ 0) :
    (d - yh) / yt * (yh / (d - yh) - 1) = (2 * yh - d) / yt := by
  have e : (d - yh) / yt * (yh / (d - yh) - 1) = ((d - yh) / (d - yh)) * yh / yt - (d - yh) / yt := by ring
  rw [e, div_self h2]; ring

/-- η = d + 2 − 2 y_h. -/
theorem scaling_fisher (d yt yh : ℝ) : 1 / yt * (2 - (d + 2 - 2 * yh)) = (2 * yh - d) / yt := by ring

theorem ising2_check :
    (0 : ℝ) + 2 * (1 / 8) + 7 / 4 = 2 ∧ (2 : ℝ) - 0 = 2 * 1 ∧ (1 / 8 : ℝ) * (15 - 1) = 7 / 4 ∧
    (1 : ℝ) * (2 - 1 / 4) = 7 / 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

theorem ising3 :
    let ν : ℝ := 0.629971
    let η : ℝ := 0.0362978
    let α := 2 - 3 * ν
    let γ := ν * (2 - η)
    let β := (2 - α - γ) / 2
    (0.1100 < α ∧ α < 0.1102) ∧ (1.2370 < γ ∧ γ < 1.2372) ∧ (0.3264 < β ∧ β < 0.3265) ∧
    (4.789 < 1 + γ / β ∧ 1 + γ / β < 4.791) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> norm_num

/-! ## Worked numbers -/

theorem mean_field_numbers : (0.17 : ℝ) ^ 2 < 3 * 0.01 ∧ 3 * 0.01 < (0.18 : ℝ) ^ 2 := by
  constructor <;> norm_num

/-- Onsager magnetisation at 0.99 T_c, given sinh 2K = 1.01263. -/
theorem onsager_number :
    (0.685 : ℝ) ^ 8 < 1 - 1 / 1.01263 ^ 4 ∧ 1 - 1 / 1.01263 ^ 4 < (0.687 : ℝ) ^ 8 := by
  constructor <;> norm_num

/-- 2^(7/4) through its fourth power. -/
theorem finite_size : (3.36 : ℝ) ^ 4 < 2 ^ 7 ∧ (2 : ℝ) ^ 7 < 3.37 ^ 4 := by constructor <;> norm_num

end

end WikiPhysics.CriticalPhenomena
