import WikiPhysics.Basic

/-!
# סיבתיות (פיזיקה) (Causality in physics)

Coordinates: `w = c t` (time measured in length units) and `x`. A Lorentz boost with
velocity `β = v / c` and `γ² (1 − β²) = 1` maps (w, x) to (γ (w − β x), γ (x − β w)).
-/

namespace WikiPhysics.Causality

/-- The interval w² − x² is the same for all inertial observers. -/
theorem interval_invariant (γ β w x : ℝ) (hγ : γ ^ 2 * (1 - β ^ 2) = 1) :
    (γ * (w - β * x)) ^ 2 - (γ * (x - β * w)) ^ 2 = w ^ 2 - x ^ 2 := by
  linear_combination (w ^ 2 - x ^ 2) * hγ

/-- If the second event is in the future light cone of the first (w > |x|) and the observer
moves slower than light (|β| < 1, γ > 0), then every observer sees the same time order:
w' = γ (w − β x) > 0. -/
theorem time_order_preserved (γ β w x : ℝ) (hγ : 0 < γ) (hβ : |β| < 1) (hw : |x| < w) :
    0 < γ * (w - β * x) := by
  have h1 : β * x ≤ |β * x| := le_abs_self _
  have h2 : |β * x| = |β| * |x| := abs_mul β x
  have h3 : |β| * |x| ≤ 1 * |x| :=
    mul_le_mul_of_nonneg_right (le_of_lt hβ) (abs_nonneg x)
  have h4 : 0 < w - β * x := by linarith
  exact mul_pos hγ h4

/-- For a spacelike separation (|x| > |w|) there is a boost (|β| < 1) that reverses the time
order: with β = 2w/x·(1/(1 + w²/x²)) one gets w' of the opposite sign. Here we show the
simplest instance: w = 1, x = 2, β = 0.75 gives w − β x < 0. -/
theorem spacelike_order_not_invariant : (1 : ℝ) - 0.75 * 2 < 0 ∧ |(0.75 : ℝ)| < 1 := by
  constructor
  · norm_num
  · rw [abs_of_pos (by norm_num)]; norm_num

end WikiPhysics.Causality
