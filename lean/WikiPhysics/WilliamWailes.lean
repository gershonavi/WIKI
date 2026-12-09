import WikiPhysics.Basic

/-!
# William Wailes — the optics of a coloured window

* Catalogue bar: refractive index of a modern crown glass (N-BK7) at the helium d line (587.5618 nm),
  n_d = 1.51680 with the standard delivery tolerance ± 0.0005. The Sellmeier coefficients come from the same
  catalogue, so this is a consistency check of the dispersion formula, as the article says.
* Theory: Sellmeier, n² = 1 + Σ Bᵢλ²/(λ² − Cᵢ) → n_d = 1.51680 — inside.
* Excluded: water's index 1.333 (a "glass" with that index would reflect only 2 %).
* Worked numbers: Fresnel R = ((n − 1)/(n + 1))², the two-surface transmittance 2n/(n² + 1),
  Beer–Lambert e^{−3} for the ruby layer, the wind pressure ½ρv².
-/

namespace WikiPhysics.WilliamWailes

axiom nd : ℝ
axiom nd_catalogue : (pm 1.51680 0.0005).mem nd

def lam2 : ℝ := 0.5875618 ^ 2
noncomputable def nSq : ℝ := 1 + 1.03961212 * lam2 / (lam2 - 0.00600069867)
  + 0.231792344 * lam2 / (lam2 - 0.0200179144) + 1.01046945 * lam2 / (lam2 - 103.560653)

theorem nSq_bounds : (1.5167 : ℝ) ^ 2 < nSq ∧ nSq < (1.5169 : ℝ) ^ 2 := by
  unfold nSq lam2; constructor <;> norm_num

theorem sellmeier_within_error_bar : (pm 1.51680 0.0005).mem (Real.sqrt nSq) := by
  obtain ⟨h1, h2⟩ := nSq_bounds
  have l : (1.5167 : ℝ) < Real.sqrt nSq := Real.lt_sqrt_of_sq_lt h1
  have u : Real.sqrt nSq < 1.5169 := by
    rw [Real.sqrt_lt' (by norm_num)]; exact h2
  constructor
  · change (1.51680:ℝ) - 0.0005 ≤ _; linarith
  · change _ ≤ (1.51680:ℝ) + 0.0005; linarith

theorem water_excluded : ¬ (pm 1.51680 0.0005).mem 1.333 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

/-- Normal-incidence reflectance of one surface. -/
noncomputable def R (n : ℝ) : ℝ := ((n - 1) / (n + 1)) ^ 2

theorem R_glass : 0.0421 < R 1.5168 ∧ R 1.5168 < 0.0422 := by unfold R; constructor <;> norm_num

/-- Summing the multiple reflections gives (1 − R)/(1 + R), which equals 2n/(n² + 1). -/
theorem two_surfaces (n : ℝ) (hn : 0 < n) : (1 - R n) / (1 + R n) = 2 * n / (n ^ 2 + 1) := by
  unfold R
  have h1 : n + 1 ≠ 0 := by linarith
  have h2 : (n + 1) ^ 2 + (n - 1) ^ 2 ≠ 0 := ne_of_gt (by nlinarith)
  have h3 : n ^ 2 + 1 ≠ 0 := ne_of_gt (by nlinarith)
  rw [div_pow, one_sub_div (pow_ne_zero 2 h1), one_add_div (pow_ne_zero 2 h1),
    div_div_div_cancel_right₀ (pow_ne_zero 2 h1), div_eq_div_iff h2 h3]
  ring

theorem pane_transmittance : 0.919 < 2 * (1.5168 : ℝ) / (1.5168 ^ 2 + 1) ∧ 2 * (1.5168 : ℝ) / (1.5168 ^ 2 + 1) < 0.9192 := by
  constructor <;> norm_num

/-- Ruby layer e^{−3} < 0.05 (using e > 2.7182818283). -/
theorem ruby_layer : Real.exp (-3) < 0.05 := by
  have he := Real.exp_one_gt_d9
  have : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  rw [Real.exp_neg, this, inv_lt_comm₀ (by positivity) (by norm_num)]
  nlinarith [pow_lt_pow_left₀ he (by norm_num) (by norm_num : (3:ℕ) ≠ 0)]

/-- Dynamic wind pressure at 30 m/s and the load on 50 m². -/
theorem wind : (1 / 2 : ℝ) * 1.225 * 30 ^ 2 * 50 = 27562.5 := by norm_num

end WikiPhysics.WilliamWailes
