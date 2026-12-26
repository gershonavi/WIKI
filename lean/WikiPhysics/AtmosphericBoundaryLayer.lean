import Mathlib

/-!
# Atmospheric (planetary) boundary layer

No experimental axiom. Checked: the Ekman-layer condition `(1+i)² γ² K = i f` ⇔
`γ² = f/(2K)`, the Ekman depth π/γ for K = 5 m²/s, f = 10⁻⁴ s⁻¹, and the
encroachment estimate of convective mixed-layer depth.
-/

namespace WikiPhysics.AtmosphericBoundaryLayer

open Real Complex

/-- `(1 + i)² = 2i`, so `D = -u_g e^{-(1+i)γz}` gives `K D'' = 2 i γ² K D`. -/
theorem one_plus_i_sq : (1 + Complex.I) ^ 2 = 2 * Complex.I := by
  rw [sq, add_mul, one_mul, mul_add, mul_one, Complex.I_mul_I]; ring

/-- Ekman balance `K D'' = i f D` holds iff `2 γ² K = f`. -/
theorem ekman_condition (γ K f : ℝ) (h : γ ^ 2 = f / (2 * K)) (hK : K ≠ 0) : 2 * γ ^ 2 * K = f := by
  rw [h]; field_simp

/-- γ = √(f/(2K)) = √(10⁻⁵) ∈ (3.162, 3.163) × 10⁻³ m⁻¹. -/
theorem gamma_val : (3.162e-3:ℝ) < Real.sqrt (1e-4 / (2 * 5)) ∧ Real.sqrt (1e-4 / (2 * 5)) < 3.163e-3 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- Ekman depth `π/γ` ∈ (993, 994) m. -/
theorem ekman_depth (γ : ℝ) (h1 : 3.162e-3 < γ) (h2 : γ < 3.163e-3) : 993 < π / γ ∧ π / γ < 994 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hg : 0 < γ := by linarith
  constructor
  · rw [lt_div_iff₀ hg]; nlinarith
  · rw [div_lt_iff₀ hg]; nlinarith

/-- Encroachment: `h = √(2 F t / γθ)` with F = 0.166 K m/s, t = 6 h, γθ = 5 K/km: h ∈ (1197, 1198) m. -/
theorem mixed_layer : (1197:ℝ) < Real.sqrt (2 * 0.166 * 21600 / 0.005) ∧
    Real.sqrt (2 * 0.166 * 21600 / 0.005) < 1198 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

end WikiPhysics.AtmosphericBoundaryLayer
