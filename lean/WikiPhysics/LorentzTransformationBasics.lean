import WikiPhysics.Basic

/-!
# Lorentz transformation — טרנספורמציית לורנץ

Units with c = 1 unless c is written.

* `light_condition`: the step c² = A²(c² − v²); `time_formula`: t' from reciprocity.
* `interval_invariant`, `inverse_boost`; `light_cone_plus`, `light_cone_minus`.
* `velocity_addition_lt_one`: the sum of two speeds below 1 is below 1; `velocity_example`, `repeated`.
* `event_example`, `lamps`, `two_boosts`, `wigner_angle`; `generators`: [K_x, K_y] is a rotation generator.
* `field_invariant`.

**Experimental axioms, both with published bars:**
* the Li⁺ experiment (Botermann et al. 2014): √(ν_a ν_p/ν₁ν₂) − 1 = (1.5 ± 2.3)·10⁻⁹. `zero_within_error_bar`: special relativity predicts 0.
  `product_from_frequencies`: the published frequencies give ν_a ν_p/ν₁ν₂ = 1 + 2.95·10⁻⁹. `no_gamma_excluded`: without γ the excess would be above 0.05.
* the lifetime 64.378 ± 0.026 μs of muons with p = 3.094 GeV (CERN): `muon_within_error_bar` with m = 0.1056584 GeV and τ = 2.1970 μs.
  The momentum is used as given, without an uncertainty.
-/

namespace WikiPhysics.LorentzTransformationBasics

noncomputable section

/-- in units of 10⁻⁹ -/
axiom liResult : ℝ
axiom liResult_bar : (pm 1.5 2.3).mem liResult
/-- μs -/
axiom tauMuon : ℝ
axiom tauMuon_bar : (pm 64.378 0.026).mem tauMuon

theorem light_condition (A c v t t' : ℝ) (ht : t ≠ 0) (ht' : t' ≠ 0)
    (h1 : c * t' = A * t * (c - v)) (h2 : c * t = A * t' * (c + v)) : c ^ 2 = A ^ 2 * (c ^ 2 - v ^ 2) := by
  have h3 : (c * t') * (c * t) = (A * t * (c - v)) * (A * t' * (c + v)) := by rw [h1, h2]
  have h4 : (t * t') * (c ^ 2 - A ^ 2 * (c ^ 2 - v ^ 2)) = 0 := by linear_combination h3
  rcases mul_eq_zero.mp h4 with h5 | h5
  · rcases mul_eq_zero.mp h5 with h6 | h6
    · exact absurd h6 ht
    · exact absurd h6 ht'
  · linarith

/-- from x' = g (x − v t) and x = g (x' + v t') with g²(1 − v²) = 1 -/
theorem time_formula (g v x t x' t' : ℝ) (hv : v ≠ 0) (hg : g ^ 2 * (1 - v ^ 2) = 1) (h1 : x' = g * (x - v * t)) (h2 : x = g * (x' + v * t')) :
    t' = g * (t - v * x) := by
  have hg0 : g ≠ 0 := by
    intro h; rw [h] at hg; norm_num at hg
  have h3 : (g * v) * (t' - g * (t - v * x)) = 0 := by
    subst h1
    linear_combination -h2 - x * hg
  rcases mul_eq_zero.mp h3 with h4 | h4
  · rcases mul_eq_zero.mp h4 with h5 | h5
    · exact absurd h5 hg0
    · exact absurd h5 hv
  · linarith

theorem interval_invariant (g v x t : ℝ) (hg : g ^ 2 * (1 - v ^ 2) = 1) :
    (g * (t - v * x)) ^ 2 - (g * (x - v * t)) ^ 2 = t ^ 2 - x ^ 2 := by
  linear_combination (t ^ 2 - x ^ 2) * hg

theorem inverse_boost (g v x t : ℝ) (hg : g ^ 2 * (1 - v ^ 2) = 1) :
    g * (g * (x - v * t) + v * (g * (t - v * x))) = x := by linear_combination x * hg

theorem light_cone_plus (g v x t : ℝ) : g * (t - v * x) + g * (x - v * t) = g * (1 - v) * (t + x) := by ring

theorem light_cone_minus (g v x t : ℝ) : g * (t - v * x) - g * (x - v * t) = g * (1 + v) * (t - x) := by ring

theorem velocity_addition_lt_one (u v : ℝ) (hu : |u| < 1) (hv : |v| < 1) : (u + v) / (1 + u * v) < 1 := by
  rw [abs_lt] at hu hv
  have h : 0 < 1 + u * v := by nlinarith [hu.1, hu.2, hv.1, hv.2, mul_pos (by linarith [hu.1] : (0 : ℝ) < 1 + u) (by linarith [hv.1] : (0 : ℝ) < 1 + v), mul_pos (by linarith [hu.2] : (0 : ℝ) < 1 - u) (by linarith [hv.2] : (0 : ℝ) < 1 - v)]
  rw [div_lt_one h]
  have := mul_pos (by linarith [hu.2] : (0 : ℝ) < 1 - u) (by linarith [hv.2] : (0 : ℝ) < 1 - v)
  linarith

theorem velocity_example : ((0.6 : ℝ) + 0.6) / (1 + 0.6 * 0.6) = 15 / 17 := by norm_num

theorem repeated : ((4 : ℝ) ^ 1 - 1) / (4 ^ 1 + 1) = 0.6 ∧ ((4 : ℝ) ^ 2 - 1) / (4 ^ 2 + 1) = 15 / 17 := by norm_num

theorem gamma_06 : (1.25 : ℝ) ^ 2 * (1 - 0.6 ^ 2) = 1 := by norm_num

theorem event_example : (1.25 : ℝ) * (4 - 0.6 * 5) = 1.25 ∧ (1.25 : ℝ) * (5 - 0.6 * 4) = 3.25 ∧ (3.25 : ℝ) ^ 2 - 1.25 ^ 2 = 9 := by norm_num

theorem lamps : (1.25 : ℝ) * (0 - 0.6 * 10) = -7.5 := by norm_num

theorem two_boosts : (!![5/4, 0, -3/4; 0, 1, 0; -3/4, 0, 5/4] : Matrix (Fin 3) (Fin 3) ℚ) * !![5/4, -3/4, 0; -3/4, 5/4, 0; 0, 0, 1] =
    !![25/16, -15/16, -3/4; -3/4, 5/4, 0; -15/16, 9/16, 5/4] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

theorem wigner_angle : (9 / 16 : ℚ) / (5 / 4 + 5 / 4) = 0.225 := by norm_num

/-- on (t, x, y): boosts along x and y commute to the generator of rotations -/
theorem generators : (!![0, 1, 0; 1, 0, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℤ) * !![0, 0, 1; 0, 0, 0; 1, 0, 0] -
    !![0, 0, 1; 0, 0, 0; 1, 0, 0] * !![0, 1, 0; 1, 0, 0; 0, 0, 0] = !![0, 0, 0; 0, 0, 1; 0, -1, 0] := by decide

/-- pure magnetic field B seen by a moving observer: E' = g v B, B' = g B -/
theorem field_invariant (g v B : ℝ) (hg : g ^ 2 * (1 - v ^ 2) = 1) : (g * v * B) ^ 2 - (g * B) ^ 2 = -B ^ 2 := by
  linear_combination -(B ^ 2) * hg

theorem zero_within_error_bar : (pm 1.5 2.3).mem 0 := by
  constructor
  · show (1.5 : ℝ) - 2.3 ≤ _; norm_num
  · show _ ≤ (1.5 : ℝ) + 2.3; norm_num

theorem li_result_small : |liResult| < 3.9 := by
  obtain ⟨a, b⟩ := liResult_bar
  dsimp only [pm] at a b
  rw [abs_lt]; constructor <;> linarith

/-- 2 · 1.4745·10⁻⁹, so half of it, the square-root excess, is inside 1.5 ± 2.3 -/
theorem product_from_frequencies : (1 + 2.9e-9 : ℝ) < 384225534.98 * 777210326.98 / (546455143.0 * 546474960.7) ∧
    (384225534.98 : ℝ) * 777210326.98 / (546455143.0 * 546474960.7) < 1 + 3.0e-9 := by
  constructor <;> norm_num

theorem doppler_product (g b np na : ℝ) (hg : g ^ 2 * (1 - b ^ 2) = 1) : (np * g * (1 - b)) * (na * g * (1 + b)) = np * na := by
  linear_combination (np * na) * hg

/-- without the factor γ the ratio ν_a ν_p/ν₁ν₂ would be 1/(1 − β²) -/
theorem no_gamma_excluded : (1.12 : ℝ) < 1 / (1 - 0.338 ^ 2) := by norm_num

def gammaMu : ℝ := Real.sqrt (3.094 ^ 2 + 0.1056584 ^ 2) / 0.1056584

theorem gammaMu_bounds : (29.299 : ℝ) < gammaMu ∧ gammaMu < (29.301 : ℝ) := by
  have h1 : (3.0958 : ℝ) < Real.sqrt (3.094 ^ 2 + 0.1056584 ^ 2) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : Real.sqrt (3.094 ^ 2 + 0.1056584 ^ 2) < 3.09581 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  unfold gammaMu
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith

theorem muon_within_error_bar : (pm 64.378 0.026).mem (gammaMu * 2.1970) := by
  obtain ⟨a, b⟩ := gammaMu_bounds
  constructor
  · show (64.378 : ℝ) - 0.026 ≤ _; linarith
  · show _ ≤ (64.378 : ℝ) + 0.026; linarith

theorem muon_without_dilation_excluded : (2.197 : ℝ) < tauMuon := by
  obtain ⟨a, b⟩ := tauMuon_bar
  dsimp only [pm] at a
  linarith

end

end WikiPhysics.LorentzTransformationBasics
