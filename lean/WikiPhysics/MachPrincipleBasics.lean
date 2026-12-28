import Mathlib

/-!
# Mach's principle — עקרון מאך

The principle itself is a conjecture and is NOT proved or disproved here.

* `bucket`: z = ω²r²/(2g) has slope ω²r/g (derivative proved); `bucket_number`: 2.0 cm.
* `universe_order_one`: 4πGρR²/(3c²) with the rounded inputs of the article lies between 1.5 and 1.7.
* `shells`: a shell of thickness dR at distance R contributes 4πGρR dR/c², growing with R.
* `gyro_rate`: GJ/(2c²r³) is between 6.2·10⁻¹⁵ and 6.4·10⁻¹⁵ rad/s for Gravity Probe B.
* `frame_dragging_within_error_bar`: the published full prediction 39.2 mas/yr lies inside the PUBLISHED result 37.2 ± 7.2 (axiom, Everitt et al. 2011);
  `dragging_exists`: zero dragging is excluded by the bar.
-/

namespace WikiPhysics.MachPrincipleBasics

noncomputable section

theorem bucket (w g r : ℝ) : HasDerivAt (fun x : ℝ => w ^ 2 * x ^ 2 / (2 * g)) (w ^ 2 * r / g) r := by
  have h := ((hasDerivAt_pow 2 r).const_mul (w ^ 2)).div_const (2 * g)
  refine h.congr_deriv ?_
  push_cast
  by_cases hg : g = 0
  · rw [hg]; simp
  · first | (field_simp; done) | (field_simp; ring) | (norm_num; field_simp)

theorem bucket_number : 0.0201 < (2 * Real.pi) ^ 2 * 0.1 ^ 2 / (2 * 9.81) ∧ (2 * Real.pi) ^ 2 * 0.1 ^ 2 / (2 * 9.81) < 0.0202 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith

theorem universe_order_one : 1.5 < 4 * Real.pi * 6.674e-11 * 2.7e-27 * 4.4e26 ^ 2 / (3 * 2.998e8 ^ 2) ∧
    4 * Real.pi * 6.674e-11 * 2.7e-27 * 4.4e26 ^ 2 / (3 * 2.998e8 ^ 2) < 1.7 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num; linarith
  · rw [div_lt_iff₀ (by norm_num)]; norm_num; linarith

theorem shells (G rho R c : ℝ) (hR : R ≠ 0) : G * (4 * Real.pi * R ^ 2 * rho) / (R * c ^ 2) = 4 * Real.pi * G * rho * R / c ^ 2 := by
  by_cases hc : c = 0
  · rw [hc]; simp
  · first | (field_simp; done) | (field_simp; ring)

theorem gyro_rate : (6.2e-15 : ℝ) < 6.674e-11 * 5.86e33 / (2 * 2.998e8 ^ 2 * 7.013e6 ^ 3) ∧
    (6.674e-11 : ℝ) * 5.86e33 / (2 * 2.998e8 ^ 2 * 7.013e6 ^ 3) < 6.4e-15 := by constructor <;> norm_num

axiom frameDragging : ℝ
axiom frameDragging_bar : |frameDragging - 37.2| ≤ 7.2

theorem frame_dragging_within_error_bar : |(39.2 : ℝ) - 37.2| ≤ 7.2 := by rw [abs_le]; constructor <;> norm_num

theorem dragging_exists : 29 < frameDragging := by
  have h := abs_le.mp frameDragging_bar
  linarith [h.1]

end

end WikiPhysics.MachPrincipleBasics
