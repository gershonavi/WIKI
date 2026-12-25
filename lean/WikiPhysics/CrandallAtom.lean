import WikiPhysics.Basic

/-!
# Crandall's atom (אטום קרנדל)

**No experimental axiom.** Crandall's atom is an exactly solvable model (two particles in
a harmonic trap with an inverse-square repulsion `λ/r₁₂²`); there is no measured system
whose numbers are compared here. The file checks the exact solution:
* the effective angular number `l' = −½ + √((l + ½)² + λ)` satisfies
  `l'(l' + 1) = l(l + 1) + λ` (the repulsion only shifts the centrifugal barrier);
* for `l = 0`, `λ = 1`: `x = −½ + √(5/4)` satisfies `x² + x = 1` (golden-ratio conjugate),
  and `0.618 < x < 0.6181`;
* the exact ground-state energy `ω(5/2 + √(1/4 + λ))` reduces to `3ω` at `λ = 0` and is
  below the first-order estimate `ω(3 + λ)` for `λ > 0`.
-/

namespace WikiPhysics.CrandallAtom

open Real

theorem effective_l (l g : ℝ) (hpos : 0 ≤ (l + 1 / 2) ^ 2 + g) :
    (-(1 / 2) + Real.sqrt ((l + 1 / 2) ^ 2 + g)) * (-(1 / 2) + Real.sqrt ((l + 1 / 2) ^ 2 + g) + 1)
      = l * (l + 1) + g := by
  have h := Real.sq_sqrt hpos
  nlinarith [h]

theorem golden (x : ℝ) (hx : x = -(1 / 2) + Real.sqrt (5 / 4)) : x ^ 2 + x = 1 := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 5 / 4 by norm_num)
  rw [hx]; nlinarith [h]

theorem golden_value : (0.618:ℝ) < -(1 / 2) + Real.sqrt (5 / 4) ∧ -(1 / 2) + Real.sqrt (5 / 4) < (0.6181:ℝ) := by
  constructor
  · have : (1.118:ℝ) < Real.sqrt (5 / 4) := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  · have : Real.sqrt (5 / 4) < (1.1181:ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith

theorem free_limit (ω : ℝ) : ω * (5 / 2 + Real.sqrt (1 / 4 + 0)) = 3 * ω := by
  have : Real.sqrt (1 / 4 + 0 : ℝ) = 1 / 2 := by
    rw [add_zero, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [this]; ring

/-- `√(1/4 + g) < 1/2 + g` for `g > 0`: exact energy below first-order perturbation theory. -/
theorem below_first_order (g : ℝ) (hg : 0 < g) : Real.sqrt (1 / 4 + g) < 1 / 2 + g := by
  rw [Real.sqrt_lt' (by linarith)]
  nlinarith

end WikiPhysics.CrandallAtom
