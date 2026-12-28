import WikiPhysics.Basic

/-!
# Spacetime algebra (אלגברת המרחב-זמן)

**Experimental axiom** (unit 10⁻⁹): Ives–Stilwell test with Li⁺ ions at `β = 0.338`: `√(ν₊ν₋)/ν₀ − 1 = 1.5 ± 2.3`
(Botermann et al., Phys. Rev. Lett. 113, 120405, 2014; published error).
* `sta_within_error_bar`: the rotor acts on the two light vectors by `e^α` and `e^{−α}` (`light_forward`, `light_backward`),
  so the product is 1 and the prediction 0 is inside;
* `no_dilation_excluded`: without time dilation the size of the deviation would be about `1 − √(1−β²)`, 6 %.

Algebra, in an arbitrary ring with the four generator relations: `pseudoscalar_sq` (`I² = −1`), `relative_sq`
(`(γ₁γ₀)² = 1`), `interval` (`(5γ₀+3γ₁)² = 16` with integer coefficients).
Numbers: `velocity_sum` (15/17), `field_invariant`.

Not checked: Maxwell's equations and the Dirac equation in this form, the decomposition of `ψ`.
* `product_example`: (5γ₀+3γ₁)(2γ₀+γ₁) = 7 − γ₀γ₁. `wigner`: two perpendicular boosts of v = 0.6: C² = 9/8, S² = 1/8, ratio 1/9, cosh A = 25/16. `full_turn`: the rotor of 360° is −1.
* `field_boost`: R² σ₂ with σ₁σ₂ = Iσ₃, checked as cosh² − sinh² = 1; `electron_field`: 1.28 ns and 0.128 m in 10⁶ V/m.
-/

namespace WikiPhysics.SpacetimeAlgebra

open WikiPhysics

noncomputable section

axiom dev : ℝ
axiom dev_measured : (pm 1.5 2.3).mem dev

/-- a boost in the `t, x` plane acting on coordinates -/
def boostT (a t x : ℝ) : ℝ := Real.cosh a * t + Real.sinh a * x
def boostX (a t x : ℝ) : ℝ := Real.sinh a * t + Real.cosh a * x

theorem light_forward (a : ℝ) : boostT a 1 1 = Real.exp a ∧ boostX a 1 1 = Real.exp a := by
  unfold boostT boostX
  have h := Real.cosh_add_sinh a
  constructor <;> linarith

theorem light_backward (a : ℝ) : boostT a 1 (-1) = Real.exp (-a) ∧ boostX a 1 (-1) = -Real.exp (-a) := by
  unfold boostT boostX
  have h := Real.cosh_sub_sinh a
  constructor <;> linarith

theorem product_invariant (a : ℝ) : boostT a 1 1 * boostT a 1 (-1) = 1 := by
  rw [(light_forward a).1, (light_backward a).1, ← Real.exp_add, add_neg_cancel, Real.exp_zero]

/-- predicted deviation in 10⁻⁹ -/
theorem sta_within_error_bar (a : ℝ) :
    (pm 1.5 2.3).mem ((boostT a 1 1 * boostT a 1 (-1) - 1) * 1e9) := by
  rw [product_invariant, sub_self, zero_mul]
  constructor
  · show (1.5 : ℝ) - 2.3 ≤ 0
    norm_num
  · show (0 : ℝ) ≤ 1.5 + 2.3
    norm_num

theorem no_dilation_excluded : |dev| < (1 - Real.sqrt (1 - 0.338 ^ 2)) * 1e9 := by
  have h : (1.5 : ℝ) - 2.3 ≤ dev := dev_measured.1
  have h1 : dev ≤ (1.5 : ℝ) + 2.3 := dev_measured.2
  have h2 : Real.sqrt (1 - 0.338 ^ 2) < (0.95 : ℝ) := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  rw [abs_lt]
  constructor <;> linarith

section
variable {K : Type*} [Ring K]

/-- if `a` and `b` anticommute, `(a b)² = −a² b²` -/
lemma sq_pair (a b : K) (h : b * a = -(a * b)) : a * b * (a * b) = -(a * a * (b * b)) := by
  calc a * b * (a * b) = a * (b * a) * b := by simp only [mul_assoc]
    _ = a * (-(a * b)) * b := by rw [h]
    _ = -(a * a * (b * b)) := by simp only [mul_neg, neg_mul, mul_assoc]

theorem relative_sq (g0 g1 : K) (h0 : g0 * g0 = 1) (h1 : g1 * g1 = -1) (h : g0 * g1 = -(g1 * g0)) :
    g1 * g0 * (g1 * g0) = 1 := by
  rw [sq_pair g1 g0 h, h0, h1]; simp

theorem pseudoscalar_sq (g0 g1 g2 g3 : K) (h0 : g0 * g0 = 1) (h1 : g1 * g1 = -1) (h2 : g2 * g2 = -1)
    (h3 : g3 * g3 = -1) (h10 : g1 * g0 = -(g0 * g1)) (h20 : g2 * g0 = -(g0 * g2)) (h30 : g3 * g0 = -(g0 * g3))
    (h21 : g2 * g1 = -(g1 * g2)) (h31 : g3 * g1 = -(g1 * g3)) (h32 : g3 * g2 = -(g2 * g3)) :
    g0 * g1 * (g2 * g3) * (g0 * g1 * (g2 * g3)) = -1 := by
  have a1 : g0 * g1 * (g0 * g1) = 1 := by rw [sq_pair g0 g1 h10, h0, h1]; simp
  have a2 : g2 * g3 * (g2 * g3) = -1 := by rw [sq_pair g2 g3 h32, h2, h3]; simp
  have c0 : g2 * g3 * g0 = g0 * (g2 * g3) := by
    calc g2 * g3 * g0 = g2 * (g3 * g0) := by rw [mul_assoc]
      _ = g2 * -(g0 * g3) := by rw [h30]
      _ = -(g2 * g0 * g3) := by simp only [mul_neg, mul_assoc]
      _ = -(-(g0 * g2) * g3) := by rw [h20]
      _ = g0 * (g2 * g3) := by simp only [neg_mul, neg_neg, mul_assoc]
  have c1 : g2 * g3 * g1 = g1 * (g2 * g3) := by
    calc g2 * g3 * g1 = g2 * (g3 * g1) := by rw [mul_assoc]
      _ = g2 * -(g1 * g3) := by rw [h31]
      _ = -(g2 * g1 * g3) := by simp only [mul_neg, mul_assoc]
      _ = -(-(g1 * g2) * g3) := by rw [h21]
      _ = g1 * (g2 * g3) := by simp only [neg_mul, neg_neg, mul_assoc]
  have c : g2 * g3 * (g0 * g1) = g0 * g1 * (g2 * g3) := by
    calc g2 * g3 * (g0 * g1) = g2 * g3 * g0 * g1 := by simp only [mul_assoc]
      _ = g0 * (g2 * g3) * g1 := by rw [c0]
      _ = g0 * (g2 * g3 * g1) := by simp only [mul_assoc]
      _ = g0 * (g1 * (g2 * g3)) := by rw [c1]
      _ = g0 * g1 * (g2 * g3) := by simp only [mul_assoc]
  calc g0 * g1 * (g2 * g3) * (g0 * g1 * (g2 * g3)) = g0 * g1 * (g2 * g3 * (g0 * g1)) * (g2 * g3) := by
        simp only [mul_assoc]
    _ = g0 * g1 * (g0 * g1 * (g2 * g3)) * (g2 * g3) := by rw [c]
    _ = g0 * g1 * (g0 * g1) * (g2 * g3 * (g2 * g3)) := by simp only [mul_assoc]
    _ = -1 := by rw [a1, a2]; simp

theorem interval (g0 g1 : K) (h0 : g0 * g0 = 1) (h1 : g1 * g1 = -1) (h : g1 * g0 = -(g0 * g1)) :
    (5 * g0 + 3 * g1) * (5 * g0 + 3 * g1) = 16 := by
  have e : (5 * g0 + 3 * g1) * (5 * g0 + 3 * g1)
      = 25 * (g0 * g0) + 15 * (g0 * g1 + g1 * g0) + 9 * (g1 * g1) := by noncomm_ring
  rw [e, h0, h1, h, add_neg_cancel, mul_zero, add_zero, mul_one, mul_neg, mul_one]
  norm_num
end

/-- `tanh (ln 4) = 15/17`, and the same from the velocity-addition formula -/
theorem velocity_sum : ((4 - 1 / 4) / (4 + 1 / 4) : ℝ) = 15 / 17 ∧ ((0.6 + 0.6) / (1 + 0.6 * 0.6) : ℝ) = 15 / 17 := by
  constructor <;> norm_num

theorem field_invariant : (1.25 : ℝ) ^ 2 - 0.75 ^ 2 = 1 := by norm_num

section
variable {K : Type*} [Ring K]
theorem product_example (g0 g1 : K) (h0 : g0 * g0 = 1) (h1 : g1 * g1 = -1) (h : g1 * g0 = -(g0 * g1)) :
    (5 * g0 + 3 * g1) * (2 * g0 + g1) = 7 - g0 * g1 := by
  have e : (5 * g0 + 3 * g1) * (2 * g0 + g1) = 10 * (g0 * g0) + 3 * (g1 * g1) + 5 * (g0 * g1) + 6 * (g1 * g0) := by
    noncomm_ring
  have a : (5 : K) * (g0 * g1) - 6 * (g0 * g1) = -(g0 * g1) := by
    rw [← sub_mul, show (5 : K) - 6 = -1 by norm_num, neg_mul, one_mul]
  have b : (10 : K) + -3 = 7 := by norm_num
  rw [e, h0, h1, h, mul_one, mul_neg, mul_neg, mul_one]
  calc (10 : K) + -3 + 5 * (g0 * g1) + -(6 * (g0 * g1)) = 10 + -3 + (5 * (g0 * g1) - 6 * (g0 * g1)) := by
        rw [sub_eq_add_neg, add_assoc]
    _ = 7 - g0 * g1 := by rw [a, b, sub_eq_add_neg]
end

/-- C² = (cosh α + 1)/2 and S² = (cosh α − 1)/2 with cosh α = 5/4 -/
theorem wigner : ((5 / 4 + 1) / 2 : ℝ) = 9 / 8 ∧ ((5 / 4 - 1) / 2 : ℝ) = 1 / 8 ∧ ((1 / 8) / (9 / 8) : ℝ) = 1 / 9 ∧
    (2 * ((9 / 8) ^ 2 + (1 / 8) ^ 2) - 1 : ℝ) = (5 / 4) ^ 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

theorem full_turn : Real.cos (2 * Real.pi / 2) = -1 ∧ Real.sin (2 * Real.pi / 2) = 0 := by
  have e : 2 * Real.pi / 2 = Real.pi := by ring
  rw [e]
  exact ⟨Real.cos_pi, Real.sin_pi⟩

theorem field_boost (E a : ℝ) : (E * Real.cosh a) ^ 2 - (E * Real.sinh a) ^ 2 = E ^ 2 := by
  have h := Real.cosh_sq a
  linear_combination E ^ 2 * h

theorem electron_field : |(0.75 * 9.1094e-31 * 2.998e8 / (1.60218e-19 * 1e6) * 1e9 : ℝ) - 1.28| < 0.005 ∧
    |(0.511 * (1.25 - 1) : ℝ) - 0.128| < 0.001 := by
  constructor <;> (rw [abs_lt]; constructor <;> norm_num)

end

end WikiPhysics.SpacetimeAlgebra
