import WikiPhysics.Basic

/-!
# Rapidity (רפידיות)

* **Boosts compose by adding rapidities.** cosh(a+b) = cosh a cosh b + sinh a sinh b and
  sinh(a+b) = sinh a cosh b + cosh a sinh b: the product of the boost matrices Λ(a)Λ(b) is Λ(a+b).
* **Hyperbola.** cosh²w − sinh²w = 1, i.e. γ² − (βγ)² = 1.
* **0.5c ⊕ 0.5c = 0.8c.** (0.5 + 0.5)/(1 + 0.25) = 0.8. Doppler factors multiply:
  √((1+0.5)/(1−0.5)) = √3, and √3 · √3 = 3 = √((1+0.8)/(1−0.8)).
* **One year at 1 g.** w = gτ/c with g = 9.80665 m/s², τ = 1 Julian year: between 1.032 and 1.033.
-/

namespace WikiPhysics.Rapidity

theorem boost_composition (a b : ℝ) :
    Real.cosh (a + b) = Real.cosh a * Real.cosh b + Real.sinh a * Real.sinh b ∧
    Real.sinh (a + b) = Real.sinh a * Real.cosh b + Real.cosh a * Real.sinh b :=
  ⟨Real.cosh_add a b, Real.sinh_add a b⟩

theorem hyperbola (w : ℝ) : Real.cosh w ^ 2 - Real.sinh w ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq w

theorem half_plus_half : ((0.5 : ℝ) + 0.5) / (1 + 0.5 * 0.5) = 0.8 := by norm_num

theorem doppler_multiply :
    Real.sqrt ((1 + 0.5) / (1 - 0.5)) = Real.sqrt 3 ∧ Real.sqrt 3 * Real.sqrt 3 = 3 ∧
    Real.sqrt ((1 + 0.8) / (1 - 0.8)) = 3 := by
  refine ⟨by norm_num, Real.mul_self_sqrt (by norm_num), ?_⟩
  rw [show ((1 : ℝ) + 0.8) / (1 - 0.8) = 3 ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

theorem one_g_year : (1.032 : ℝ) < 9.80665 * 31557600 / c ∧ (9.80665 : ℝ) * 31557600 / c < 1.033 := by
  unfold c; constructor <;> norm_num

end WikiPhysics.Rapidity
