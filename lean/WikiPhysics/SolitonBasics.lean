import Mathlib

/-!
# Soliton — סוליטון

* `profile_ode`: with S = sech², S'' = k²(4S − 6S²), the profile u = 2k²S and the speed c = 4k² satisfy −c·u + 3u² + u'' = 0
  (travelling wave of u_t + 6uu_x + u_xxx = 0, integrated once). `first_integral`: ½u'² = (c/2)u² − u³ with u' = −4k³ S·th, S = 1 − th².
* `two_from_one_area`, `two_from_one_square`: the hump 6 sech² has the same ∫u and ∫u² as the solitons k = 2 and k = 1.
* `fast_far_after`: dividing Hirota's F by e^{θ₂} leaves 1 + A·e^{θ₁} + small terms (algebraic identity).
* `kink_energy_density`: ½φ'² + 1 − cos φ = φ'² for φ' = 2 sin(φ/2).
* `russell_within_error_bar`: the KdV speed for the Union Canal (published dimensions 37 ft and 20 ft wide, 5 ft deep; wave 1¼ ft high) lies within
  Russell's own "eight or nine miles an hour" (axiom: 8.5 ± 0.5 mph; the bar is OUR reading of his words, he gave no error bar).
* `fibre_power`, `tsunami`: worked numbers.
-/

namespace WikiPhysics.SolitonBasics

noncomputable section

theorem profile_ode (k S : ℝ) : -(4 * k ^ 2) * (2 * k ^ 2 * S) + 3 * (2 * k ^ 2 * S) ^ 2 + 2 * k ^ 2 * (k ^ 2 * (4 * S - 6 * S ^ 2)) = 0 := by ring

theorem first_integral (k T : ℝ) :
    (1 / 2) * (-(4 * k ^ 3) * (1 - T ^ 2) * T) ^ 2 =
      (4 * k ^ 2) / 2 * (2 * k ^ 2 * (1 - T ^ 2)) ^ 2 - (2 * k ^ 2 * (1 - T ^ 2)) ^ 3 := by ring

/-- ∫ sech² = 2 and ∫ sech⁴ = 4/3 are used as numbers here -/
theorem two_from_one_area : (6 : ℝ) * 2 = 4 * 2 + 4 * 1 := by norm_num
theorem two_from_one_square : (36 : ℝ) * (4 / 3) = 16 / 3 * 2 ^ 3 + 16 / 3 * 1 ^ 3 := by norm_num

theorem fast_far_after (A x y : ℝ) (hy : y ≠ 0) : 1 + x + y + A * (x * y) = y * (1 + A * x + (1 + x) / y) := by
  first | (field_simp; done) | (field_simp; ring)

theorem kink_energy_density (φ : ℝ) :
    (1 / 2) * (2 * Real.sin (φ / 2)) ^ 2 + (1 - Real.cos φ) = (2 * Real.sin (φ / 2)) ^ 2 := by
  have h : Real.cos φ = 1 - 2 * Real.sin (φ / 2) ^ 2 := by
    have h1 := Real.cos_two_mul (φ / 2)
    have h2 := Real.sin_sq_add_cos_sq (φ / 2)
    have h3 : 2 * (φ / 2) = φ := by ring
    rw [h3] at h1
    linarith
  rw [h]; ring

/-- effective depth: cross-section over surface width, metres -/
def depth : ℝ := 1.5 * ((11.3 + 6.1) / 2) / 11.3

def c0 : ℝ := Real.sqrt (9.81 * depth)

theorem c0_bounds : 3.36 < c0 ∧ c0 < 3.37 := by
  unfold c0 depth
  constructor
  · apply Real.lt_sqrt_of_sq_lt; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- KdV speed in miles per hour for a wave of height 0.38 m -/
def kdvSpeed : ℝ := c0 * (1 + 0.38 / (2 * depth)) / 0.44704

theorem kdvSpeed_bounds : 8.7 < kdvSpeed ∧ kdvSpeed < 8.8 := by
  obtain ⟨h1, h2⟩ := c0_bounds
  have a : (1.164 : ℝ) < 1 + 0.38 / (2 * depth) := by unfold depth; norm_num
  have b : 1 + 0.38 / (2 * depth) < (1.165 : ℝ) := by unfold depth; norm_num
  unfold kdvSpeed
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith

axiom russellSpeed : ℝ
axiom russellSpeed_bar : |russellSpeed - 8.5| ≤ 0.5

theorem russell_within_error_bar : |kdvSpeed - 8.5| < 0.5 := by
  obtain ⟨h1, h2⟩ := kdvSpeed_bounds
  rw [abs_lt]; constructor <;> linarith

theorem russell_difference : |kdvSpeed - russellSpeed| < 0.8 := by
  have h := abs_le.mp russellSpeed_bar
  obtain ⟨h1, h2⟩ := kdvSpeed_bounds
  rw [abs_lt]; constructor <;> linarith [h.1, h.2]

/-- the width Δ² = 4h³/(3a): Δ is between 2.32 and 2.33 m -/
theorem width : (2.32 : ℝ) ^ 2 < 4 * depth ^ 3 / (3 * 0.38) ∧ 4 * depth ^ 3 / (3 * 0.38) < (2.33 : ℝ) ^ 2 := by
  unfold depth; constructor <;> norm_num

theorem fibre_power : (0.51 : ℝ) < 21.7 / (1.3 * (10 / 1.763) ^ 2) ∧ (21.7 : ℝ) / (1.3 * (10 / 1.763) ^ 2) < 0.52 := by
  constructor <;> norm_num

theorem tsunami : (290e3 : ℝ) ^ 2 < 4 * 4000 ^ 3 / 3 ∧ (4 : ℝ) * 4000 ^ 3 / 3 < 293e3 ^ 2 ∧ (530000 : ℝ) < 200 * (2 * 4000 / 3) := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

end

end WikiPhysics.SolitonBasics
