import WikiPhysics.Basic

/-!
# Probability amplitude (אמפליטודת הסתברות)

* **Interference term.** |a + b|² = |a|² + |b|² + 2 Re(a b̄) for complex amplitudes (Mathlib's
  `Complex.normSq_add`): the cross term is what is missing when probabilities, not amplitudes, are added.
* **Photon (1/√3, −i√(2/3)).** Normalized: 1/3 + 2/3 = 1. Probability for the right-circular
  outcome: (1/√3 + √(2/3))²/2 = 1/2 + √2/3, between 0.971 and 0.972; for the diagonal outcome: 1/2.
* **Three polarizers** at 0°, 45°, 90°: cos²(π/4)·cos²(π/4) = 1/4 of the photons passing the first
  get through; without the middle one, cos²(π/2) = 0.
* **Step potential**, E = 2V₀: k₂ = k₁/√2. Reflection ((k₁ − k₂)/(k₁ + k₂))² and transmission
  (k₂/k₁)·(2k₁/(k₁ + k₂))² always add to 1 (probability-current conservation); here R = 17 − 12√2,
  between 0.0294 and 0.0295.
* **Particle in a box**, ground state: probability to be in the left third 1/3 − √3/(4π),
  between 0.195 and 0.196.
-/

namespace WikiPhysics.ProbabilityAmplitude

open Real

theorem interference (a b : ℂ) :
    Complex.normSq (a + b) = Complex.normSq a + Complex.normSq b + 2 * (a * (starRingEnd ℂ) b).re :=
  Complex.normSq_add a b

theorem photon_normalized : (Real.sqrt (1 / 3)) ^ 2 + (Real.sqrt (2 / 3)) ^ 2 = 1 := by
  rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num

theorem sqrt2_bounds : (1.41421 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 1.41422 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem circular_probability : (0.971 : ℝ) < 1 / 2 + Real.sqrt 2 / 3 ∧ 1 / 2 + Real.sqrt 2 / 3 < 0.972 := by
  obtain ⟨l, u⟩ := sqrt2_bounds
  constructor <;> linarith

theorem three_polarizers : Real.cos (π / 4) ^ 2 * Real.cos (π / 4) ^ 2 = 1 / 4 ∧ Real.cos (π / 2) ^ 2 = 0 := by
  constructor
  · rw [Real.cos_pi_div_four]
    have h : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [h]; norm_num
  · rw [Real.cos_pi_div_two]; norm_num

theorem step_conservation (k1 k2 : ℝ) (h1 : 0 < k1) (h2 : 0 < k2) :
    ((k1 - k2) / (k1 + k2)) ^ 2 + k2 / k1 * (2 * k1 / (k1 + k2)) ^ 2 = 1 := by
  have hs : k1 + k2 ≠ 0 := by positivity
  have hk : k1 ≠ 0 := h1.ne'
  first | (field_simp; ring) | field_simp

theorem step_R_value : (0.0294 : ℝ) < 17 - 12 * Real.sqrt 2 ∧ 17 - 12 * Real.sqrt 2 < 0.0295 := by
  have l : (1.414212 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have u : Real.sqrt 2 < 1.414214 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> linarith

/-- (√2 − 1)⁴ = 17 − 12√2, the reflection coefficient at E = 2V₀. -/
theorem step_R_closed : (Real.sqrt 2 - 1) ^ 4 = 17 - 12 * Real.sqrt 2 := by
  have h : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h4 : Real.sqrt 2 ^ 4 = 4 := by linear_combination (Real.sqrt 2 ^ 2 + 2) * h
  have h3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by linear_combination Real.sqrt 2 * h
  linear_combination h4 - 4 * h3 + 6 * h

theorem box_left_third : (0.195 : ℝ) < 1 / 3 - Real.sqrt 3 / (4 * π) ∧ 1 / 3 - Real.sqrt 3 / (4 * π) < 0.196 := by
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  have l : (1.73205 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have u : Real.sqrt 3 < 1.73206 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hp : (0 : ℝ) < 4 * π := by positivity
  have a : Real.sqrt 3 / (4 * π) < 0.13826 := by rw [div_lt_iff₀ hp]; nlinarith
  have b : (0.13780 : ℝ) < Real.sqrt 3 / (4 * π) := by rw [lt_div_iff₀ hp]; nlinarith
  constructor <;> linarith

end WikiPhysics.ProbabilityAmplitude
