import WikiPhysics.Basic

/-!
# Pöschl–Teller potential (פוטנציאל פשל–טלר)

**No experimental axiom**: an exactly solvable model; the checks are of its
algebra (the article's numerical transmission values are checked against a
direct numerical integration in the figure).

Checks:
* `ground_state`: with `P = sechˢx`, `Q = sech²x` and `tanh² = 1 − Q`, the second
  derivative `ψ'' = P(s² − s²Q − sQ)` gives `−ψ'' − s(s+1)Qψ = −s²ψ`;
* `second_derivative_form`: `s²P(1 − Q) − sPQ = P(s² − s²Q − sQ)`;
* `levels_s3`: `−(3 − n)²` for `n = 0, 1, 2` is `−9, −4, −1`;
* `reflectionless_s2` / `reflectionless_s3`: `cos(5π/2) = 0` and `cos(7π/2) = 0`, so
  `T = sinh²/(sinh² + 0) = 1` (for `sinh ≠ 0`);
* `half_integer_cos`: for `s = 5/2`, `cos(3π) = −1`, so `cos² = 1` (maximal reflection);
* `trig_box_limit`: `α²(2 + 2n)² = π²(n + 1)²/L²` when `L = π/(2α)`.
-/

namespace WikiPhysics.PoschlTeller

open WikiPhysics

theorem second_derivative_form (s P Q : ℝ) :
    s ^ 2 * P * (1 - Q) - s * P * Q = P * (s ^ 2 - s ^ 2 * Q - s * Q) := by ring

theorem ground_state (s P Q : ℝ) :
    -(P * (s ^ 2 - s ^ 2 * Q - s * Q)) - s * (s + 1) * Q * P = -(s ^ 2) * P := by ring

theorem levels_s3 : -((3:ℤ) - 0) ^ 2 = -9 ∧ -((3:ℤ) - 1) ^ 2 = -4 ∧ -((3:ℤ) - 2) ^ 2 = -1 := by
  norm_num

theorem reflectionless_s2 : Real.cos (Real.pi * (2 * 2 + 1) / 2) = 0 := by
  rw [show Real.pi * (2 * 2 + 1) / 2 = Real.pi / 2 + 2 * Real.pi by ring, Real.cos_add_two_pi,
    Real.cos_pi_div_two]

theorem reflectionless_s3 : Real.cos (Real.pi * (2 * 3 + 1) / 2) = 0 := by
  rw [show Real.pi * (2 * 3 + 1) / 2 = (Real.pi / 2 + 2 * Real.pi) + Real.pi by ring,
    Real.cos_add_pi, Real.cos_add_two_pi, Real.cos_pi_div_two, neg_zero]

theorem transmission_one (sh : ℝ) (h : sh ≠ 0) : sh ^ 2 / (sh ^ 2 + 0 ^ 2) = 1 := by
  have : sh ^ 2 ≠ 0 := pow_ne_zero 2 h
  simp [this]

theorem half_integer_cos : Real.cos (Real.pi * (2 * (5 / 2) + 1) / 2) ^ 2 = 1 := by
  rw [show Real.pi * (2 * (5 / 2) + 1) / 2 = Real.pi + 2 * Real.pi by ring, Real.cos_add_two_pi,
    Real.cos_pi]
  norm_num

theorem trig_box_limit (α n : ℝ) (hα : α ≠ 0) :
    α ^ 2 * (2 + 2 * n) ^ 2 = Real.pi ^ 2 * (n + 1) ^ 2 / (Real.pi / (2 * α)) ^ 2 := by
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

end WikiPhysics.PoschlTeller
