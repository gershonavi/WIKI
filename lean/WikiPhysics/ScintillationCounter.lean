import WikiPhysics.Basic

/-!
# Scintillation counter (מונה נצנוץ)

Checks of the worked examples of the article.

* **Geometric efficiency** of a disk of radius `r` seen from a point source on its axis at distance
  `d`: `Ω/4π = ½ (1 − d/√(d² + r²))`; for `d = 3 cm`, `r = 4 cm` it is exactly `0.2`.
* **Intrinsic efficiency** `1 − e^{−μx}` with `μ = 0.27 cm⁻¹` (our rounded input for NaI at
  662 keV) and `x = 7.62 cm`: between 0.87 and 0.88.
* **Photomultiplier**: gain `4¹⁰ = 1 048 576`; `5660` photoelectrons give a charge between
  `0.95` and `0.96 nC`.
* **Dead time**: non-paralyzable correction `n = m/(1 − mτ)` (symbolic inverse of
  `m = n/(1 + nτ)`) and the example `m = 10⁵ s⁻¹`, `τ = 5 μs` → `n = 2 × 10⁵ s⁻¹`.
* **Coincidence method**: `N_β N_γ / N_c = N₀` for `N_β = ε_β N₀`, `N_γ = ε_γ N₀`,
  `N_c = ε_β ε_γ N₀` (symbolic), and the example `800 · 150 / 120 = 1000 Bq`.
* **Counting statistics**: `√10000 = 100`, a 1 % relative error.
* **Exclusion theorem**: the energy resolution of a NaI(Tl) counter at 662 keV is taken as the
  experimental axiom `R ∈ [6.5 %, 7.5 %]` (typical range; **our** bar). The photoelectron-statistics
  limit `2.355/√N_pe` with `N_pe = 662 · 38 · 0.9 · 0.25 ≈ 5660` (our inputs: light yield, light
  collection, quantum efficiency) is below 3.2 %, so photon statistics alone are excluded as the
  explanation of the measured resolution.
-/

namespace WikiPhysics.ScintillationCounter

open Real

theorem solid_angle_example : (1 / 2 : ℝ) * (1 - 3 / Real.sqrt (3 ^ 2 + 4 ^ 2)) = 0.2 := by
  rw [show ((3 : ℝ) ^ 2 + 4 ^ 2) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

theorem exp_small_bounds : (1.057 : ℝ) ≤ Real.exp 0.057 ∧ Real.exp 0.057 ≤ 1 / 0.943 := by
  constructor
  · have := Real.add_one_le_exp (0.057 : ℝ); linarith
  · have h1 := Real.add_one_le_exp (-0.057 : ℝ)
    have hp : Real.exp 0.057 * Real.exp (-0.057) = 1 := by rw [← Real.exp_add]; norm_num
    have hpos : 0 < Real.exp 0.057 := Real.exp_pos _
    rw [le_div_iff₀ (by norm_num)]
    nlinarith

theorem efficiency : 0.87 < 1 - Real.exp (-(0.27 * 7.62)) ∧ 1 - Real.exp (-(0.27 * 7.62)) < 0.88 := by
  have e0 := Real.exp_one_gt_d9
  have e1 := Real.exp_one_lt_d9
  obtain ⟨s1, s2⟩ := exp_small_bounds
  have hx : (0.27 : ℝ) * 7.62 = 1 + 1 + 0.057 + 0.0004 := by norm_num
  have h4 : (1.0004 : ℝ) ≤ Real.exp 0.0004 := by have := Real.add_one_le_exp (0.0004 : ℝ); linarith
  have h4u : Real.exp 0.0004 ≤ 1 / 0.9996 := by
    have h1 := Real.add_one_le_exp (-0.0004 : ℝ)
    have hp : Real.exp 0.0004 * Real.exp (-0.0004) = 1 := by rw [← Real.exp_add]; norm_num
    have hpos : 0 < Real.exp 0.0004 := Real.exp_pos _
    rw [le_div_iff₀ (by norm_num)]; nlinarith
  have hsplit : Real.exp (0.27 * 7.62) = Real.exp 1 * Real.exp 1 * Real.exp 0.057 * Real.exp 0.0004 := by
    rw [hx, Real.exp_add, Real.exp_add, Real.exp_add]
  have hneg : Real.exp (-(0.27 * 7.62)) = 1 / Real.exp (0.27 * 7.62) := by
    rw [Real.exp_neg, one_div]
  have hE1 : 0 < Real.exp 1 := Real.exp_pos 1
  have hlo : (7.80 : ℝ) < Real.exp (0.27 * 7.62) := by
    rw [hsplit]
    have a : (2.7182818283 : ℝ) * 2.7182818283 < Real.exp 1 * Real.exp 1 := by nlinarith
    have b : (2.7182818283 : ℝ) * 2.7182818283 * 1.057 * 1.0004 ≤
        Real.exp 1 * Real.exp 1 * Real.exp 0.057 * Real.exp 0.0004 := by
      have := mul_le_mul a.le s1 (by norm_num) (by positivity)
      exact mul_le_mul this h4 (by norm_num) (by positivity)
    have c : (7.80 : ℝ) < 2.7182818283 * 2.7182818283 * 1.057 * 1.0004 := by norm_num
    linarith
  have hhi : Real.exp (0.27 * 7.62) < 7.86 := by
    rw [hsplit]
    have a : Real.exp 1 * Real.exp 1 < (2.7182818286 : ℝ) * 2.7182818286 := by nlinarith
    have b : Real.exp 1 * Real.exp 1 * Real.exp 0.057 * Real.exp 0.0004 ≤
        (2.7182818286 : ℝ) * 2.7182818286 * (1 / 0.943) * (1 / 0.9996) := by
      have := mul_le_mul a.le s2 (Real.exp_pos _).le (by positivity)
      exact mul_le_mul this h4u (Real.exp_pos _).le (by positivity)
    have c : (2.7182818286 : ℝ) * 2.7182818286 * (1 / 0.943) * (1 / 0.9996) < 7.86 := by norm_num
    linarith
  rw [hneg]
  have hpos : 0 < Real.exp (0.27 * 7.62) := Real.exp_pos _
  constructor
  · have : 1 / Real.exp (0.27 * 7.62) < 1 / 7.80 := one_div_lt_one_div_of_lt (by norm_num) hlo
    have : (1 : ℝ) / 7.80 < 0.13 := by norm_num
    linarith
  · have : 1 / (7.86 : ℝ) < 1 / Real.exp (0.27 * 7.62) := one_div_lt_one_div_of_lt hpos hhi
    have : (0.12 : ℝ) < 1 / 7.86 := by norm_num
    linarith

theorem pmt_gain : (4 : ℝ) ^ 10 = 1048576 := by norm_num

theorem pmt_charge : 0.95e-9 < 5660 * (4 : ℝ) ^ 10 * e ∧ 5660 * (4 : ℝ) ^ 10 * e < 0.96e-9 := by
  unfold e; constructor <;> norm_num

theorem dead_time_inverse (n τ : ℝ) (hn : 0 ≤ n) (hτ : 0 ≤ τ) :
    let m := n / (1 + n * τ)
    m / (1 - m * τ) = n := by
  intro m
  have h1 : (1 + n * τ) ≠ 0 := by positivity
  have h2 : 1 - n / (1 + n * τ) * τ = 1 / (1 + n * τ) := by field_simp; ring
  show n / (1 + n * τ) / (1 - n / (1 + n * τ) * τ) = n
  rw [h2]; field_simp

theorem dead_time_example : (1e5 : ℝ) / (1 - 1e5 * 5e-6) = 2e5 := by norm_num

theorem coincidence (N0 eb eg : ℝ) (h0 : N0 ≠ 0) (hb : eb ≠ 0) (hg : eg ≠ 0) :
    (eb * N0) * (eg * N0) / (eb * eg * N0) = N0 := by
  field_simp

theorem coincidence_example : (800 : ℝ) * 150 / 120 = 1000 := by norm_num

theorem counting_stat : Real.sqrt 10000 = 100 ∧ (100 : ℝ) / 10000 = 0.01 := by
  constructor
  · rw [show (10000 : ℝ) = 100 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  · norm_num

/-! ## Energy resolution -/

axiom resolution : ℝ
/-- NaI(Tl) at 662 keV: 6.5 % to 7.5 % FWHM (typical; our bar). -/
axiom resolution_bar : (⟨0.065, 0.075⟩ : Bar).mem resolution

theorem npe : (662 : ℝ) * 38 * 0.9 * 0.25 = 5660.1 := by norm_num

theorem poisson_outside_error_bar : ¬ (⟨0.065, 0.075⟩ : Bar).mem (2.355 / Real.sqrt 5660.1) := by
  rintro ⟨h1, _⟩
  have hs : (75 : ℝ) < Real.sqrt 5660.1 := by
    calc (75 : ℝ) = Real.sqrt (75 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ < Real.sqrt 5660.1 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hpos : 0 < Real.sqrt 5660.1 := by linarith
  rw [le_div_iff₀ hpos] at h1
  nlinarith

theorem poisson_limit : 2.355 / Real.sqrt 5660.1 < 0.032 := by
  have hs : (75 : ℝ) < Real.sqrt 5660.1 := by
    calc (75 : ℝ) = Real.sqrt (75 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ < Real.sqrt 5660.1 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rw [div_lt_iff₀ (by linarith)]
  nlinarith

end WikiPhysics.ScintillationCounter
