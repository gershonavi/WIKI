import WikiPhysics.Basic

/-!
# Biquaternions — norm, zero divisors and Lorentz boosts

A biquaternion q = u + v i + w j + x k has complex coefficients; h denotes the scalar imaginary
unit (h² = −1), which commutes with i, j, k. In the 2 × 2 representation
q ↦ [[u + hv, w + hx], [−w + hx, u − hv]] the norm q q* = u² + v² + w² + x² is the determinant.

* No experimental axiom: this is algebra. The physics content (Lorentz boosts) is checked as
  identities.
* `norm_is_det`: (u + hv)(u − hv) − (w + hx)(−w + hx) = u² + v² + w² + x² when h² = −1.
* `zero_divisor`: for q = 1 + h i the diagonal entries of its matrix are 1 + h·h = 0 and
  1 − h·h = 2, so q is singular, and q q* = 1 − (h i)² = 1 − 1 = 0.
* `four_square`: the quaternion product formula makes the norm multiplicative,
  N(pq) = N(p)N(q) (Euler's four-square identity, valid over any commutative ring, so also for
  complex coefficients).
* `boost_preserves_interval`: (t cosh a − x sinh a)² − (x cosh a − t sinh a)² = t² − x².
* `velocity_addition`: two rapidities of speed 0.5c compose to (0.5 + 0.5)/(1 + 0.25) = 0.8c.
-/

namespace WikiPhysics.Biquaternion

theorem norm_is_det {R : Type*} [CommRing R] (u v w x h : R) (hh : h ^ 2 = -1) :
    (u + h * v) * (u - h * v) - (w + h * x) * (-w + h * x) = u ^ 2 + v ^ 2 + w ^ 2 + x ^ 2 := by
  linear_combination (-(v ^ 2) - x ^ 2) * hh

theorem zero_divisor {R : Type*} [CommRing R] (h : R) (hh : h ^ 2 = -1) :
    1 + h * h = 0 ∧ 1 - h * h = 2 := by
  constructor
  · linear_combination hh
  · linear_combination -hh

theorem four_square {R : Type*} [CommRing R] (a1 b1 c1 d1 a2 b2 c2 d2 : R) :
    (a1 * a2 - b1 * b2 - c1 * c2 - d1 * d2) ^ 2 + (a1 * b2 + b1 * a2 + c1 * d2 - d1 * c2) ^ 2 +
      (a1 * c2 - b1 * d2 + c1 * a2 + d1 * b2) ^ 2 + (a1 * d2 + b1 * c2 - c1 * b2 + d1 * a2) ^ 2 =
    (a1 ^ 2 + b1 ^ 2 + c1 ^ 2 + d1 ^ 2) * (a2 ^ 2 + b2 ^ 2 + c2 ^ 2 + d2 ^ 2) := by
  ring

theorem boost_preserves_interval (t x a : ℝ) :
    (t * Real.cosh a - x * Real.sinh a) ^ 2 - (x * Real.cosh a - t * Real.sinh a) ^ 2 =
      t ^ 2 - x ^ 2 := by
  have h := Real.cosh_sq_sub_sinh_sq a
  linear_combination (t ^ 2 - x ^ 2) * h

theorem velocity_addition : ((0.5 : ℝ) + 0.5) / (1 + 0.5 * 0.5) = 0.8 := by norm_num

end WikiPhysics.Biquaternion
