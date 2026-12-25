import Mathlib

/-!
# Scattering coefficient

No experimental axiom: the inputs (refractive index of air, number density, droplet
size, tissue optical properties) are textbook values; the file checks the article's
arithmetic and the algebra of the definitions.

* Rayleigh scattering coefficient of air at 550 nm (without the King factor):
  `μ_s = (32 π³ / 3) (n - 1)² / (λ⁴ N) ∈ (1.09, 1.11) × 10⁻⁵ m⁻¹`.
* λ⁻⁴ law: `(700/450)^4 ∈ (5.85, 5.86)`.
* Transmission through independent processes multiplies: `e^{-μ_a z} e^{-μ_s z} = e^{-(μ_a+μ_s) z}`.
* Reduced scattering coefficient and diffusion-theory penetration depth in tissue.
-/

namespace WikiPhysics.ScatteringCoefficient

open Real

/-- Rational prefactor `(32/3)(n-1)²/(λ⁴ N)` with n - 1 = 2.78e-4, λ = 550 nm,
N = 2.547e25 m⁻³. -/
noncomputable def K : ℝ := (32 / 3) * (278 / 1000000) ^ 2 / ((55 / 100000000) ^ 4 * (2547 * 10 ^ 22))

theorem K_bounds : (3.53e-7 : ℝ) < K ∧ K < 3.55e-7 := by
  unfold K; constructor <;> norm_num

theorem pi_cube_bounds : (30.95 : ℝ) < π ^ 3 ∧ π ^ 3 < 31.26 := by
  have h1 : (3.14:ℝ) ^ 3 < π ^ 3 :=
    pow_lt_pow_left₀ Real.pi_gt_d2 (by norm_num) (by norm_num)
  have h2 : π ^ 3 < (3.15:ℝ) ^ 3 :=
    pow_lt_pow_left₀ Real.pi_lt_d2 Real.pi_pos.le (by norm_num)
  constructor
  · norm_num at h1; linarith
  · norm_num at h2; linarith

theorem rayleigh_air : (1.09e-5 : ℝ) < π ^ 3 * K ∧ π ^ 3 * K < 1.11e-5 := by
  obtain ⟨k1, k2⟩ := K_bounds
  obtain ⟨p1, p2⟩ := pi_cube_bounds
  constructor
  · nlinarith [mul_pos (sub_pos.2 p1) (sub_pos.2 k1)]
  · have hK : 0 < K := by linarith
    nlinarith [mul_pos (sub_pos.2 p2) hK, mul_pos (sub_pos.2 k2) (by linarith : (0:ℝ) < π ^ 3)]

/-- Blue (450 nm) is scattered (700/450)⁴ ≈ 5.86 times more strongly than red (700 nm). -/
theorem blue_red : (5.85 : ℝ) < (700 / 450) ^ 4 ∧ ((700:ℝ) / 450) ^ 4 < 5.86 := by
  constructor <;> norm_num

/-- Independent attenuation processes: transmissions multiply, coefficients add. -/
theorem coefficients_add (μa μs z : ℝ) :
    Real.exp (-(μa * z)) * Real.exp (-(μs * z)) = Real.exp (-((μa + μs) * z)) := by
  rw [← Real.exp_add]; ring_nf

/-- Single-scattering albedo lies in [0, 1]. -/
theorem albedo_le_one (μa μs : ℝ) (ha : 0 ≤ μa) (hs : 0 ≤ μs) (h : 0 < μa + μs) :
    0 ≤ μs / (μa + μs) ∧ μs / (μa + μs) ≤ 1 := by
  constructor
  · positivity
  · rw [div_le_one h]; linarith

/-- Tissue: μ_s = 10 /mm, g = 0.9 ⇒ μ_s' = μ_s (1 - g) = 1 /mm. -/
theorem reduced_scattering : (10:ℝ) * (1 - 9 / 10) = 1 := by norm_num

/-- Diffusion theory: μ_eff = √(3 μ_a (μ_a + μ_s')) with μ_a = 0.01 /mm, μ_s' = 1 /mm
lies in (0.174, 0.175) /mm. -/
theorem mu_eff : (0.174 : ℝ) < Real.sqrt (3 * (1 / 100) * (1 / 100 + 1)) ∧
    Real.sqrt (3 * (1 / 100) * (1 / 100 + 1)) < 0.175 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

end WikiPhysics.ScatteringCoefficient
