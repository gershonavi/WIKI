import Mathlib

/-!
# Plasma echo — ballistic phase algebra

No experimental axiom: the file checks the echo condition and the worked numbers.
-/

namespace WikiPhysics.PlasmaEcho

/-- Echo time `t = k2 τ / (k2 - k1)` makes the second-order phase velocity-independent:
`k2 (t - τ) - k1 t = 0`. -/
theorem echo_phase (k1 k2 τ : ℝ) (h : k2 - k1 ≠ 0) :
    k2 * (k2 * τ / (k2 - k1) - τ) - k1 * (k2 * τ / (k2 - k1)) = 0 := by
  first | (field_simp; ring) | field_simp

/-- The echo comes after the second pulse when `0 < k1 < k2` and `τ > 0`. -/
theorem echo_after (k1 k2 τ : ℝ) (h1 : 0 < k1) (h12 : k1 < k2) (hτ : 0 < τ) :
    τ < k2 * τ / (k2 - k1) := by
  have hd : 0 < k2 - k1 := by linarith
  rw [lt_div_iff₀ hd]
  nlinarith

/-- Temporal example: k1 = 1, k2 = 3/2 (rad/cm), τ = 10 μs ⇒ echo at 30 μs, k3 = 1/2. -/
theorem temporal_example : (3/2 : ℝ) * 10 / (3/2 - 1) = 30 ∧ (3/2 : ℝ) - 1 = 1/2 := by
  constructor <;> norm_num

/-- Spatial example: f1 = 20 MHz, f2 = 30 MHz, l = 5 cm ⇒ echo at 15 cm, 10 MHz. -/
theorem spatial_example : (30 : ℝ) * 5 / (30 - 20) = 15 := by norm_num

/-- Uniqueness: the echo time is the only zero of the (linear) phase coefficient. -/
theorem echo_unique (k1 k2 τ t : ℝ) (h : k2 - k1 ≠ 0) (ht : k2 * (t - τ) - k1 * t = 0) :
    t = k2 * τ / (k2 - k1) := by
  rw [eq_div_iff h]
  linear_combination ht

end WikiPhysics.PlasmaEcho
