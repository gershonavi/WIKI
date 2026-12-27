import Mathlib

/-!
# Exterior algebra — אלגברה חיצונית

Coordinate checks of the formulas and worked examples in the article. A bivector in ℝ² is stored by
its single coefficient on e₁∧e₂, a bivector in ℝ³ by (p₁₂, p₁₃, p₂₃), and in ℝ⁴ by its six
coefficients p_ij = u_i v_j − u_j v_i.

* `w2_antisymm`, `w2_alt`, `w2_bilin`: the plane wedge v∧w = (v₁w₂ − v₂w₁) e₁∧e₂ is antisymmetric,
  alternating and linear in the first slot.
* `w2_example`: (3,1)∧(1,2) = 5 e₁∧e₂.
* `det_from_wedge`: f(v)∧f(w) = (det f) v∧w for a 2×2 matrix f; `det_example`: [[2,1],[1,3]] gives 5.
* `hodge_cross`: the Hodge dual (p₂₃, −p₁₃, p₁₂) of u∧v in ℝ³ is the cross product u×v;
  `w3_example`: (1,2,0)∧(0,1,3) = e₁₂ + 3e₁₃ + 6e₂₃, dual (6,−3,1).
* `triple_is_det`: (u∧v)∧w has coefficient det[u v w]; `triple_example`: 7.
* `lagrange_identity`: |u∧v|² = |u|²|v|² − (u·v)² (Gram determinant); example 46 = 5·10 − 2².
* `plucker`: every decomposable bivector in ℝ⁴ satisfies p₁₂p₃₄ − p₁₃p₂₄ + p₁₄p₂₃ = 0;
  `not_decomposable`: e₁∧e₂ + e₃∧e₄ violates it, so it is not a single wedge.
* `dims`: Σ_k C(n,k) = 2ⁿ for n = 3, 4; C(4,2) = 6 (components of the electromagnetic 2-form);
  C(3,2) = 3 (two fermions in three orbitals).

Pure mathematics: there is no experimental axiom.
-/

namespace WikiPhysics.ExteriorAlgebra

noncomputable section

/-- Coefficient of e₁∧e₂ in v∧w (ℝ²). -/
def w2 (v1 v2 w1 w2' : ℝ) : ℝ := v1 * w2' - v2 * w1

theorem w2_antisymm (a b c d : ℝ) : w2 a b c d = -w2 c d a b := by unfold w2; ring

theorem w2_alt (a b : ℝ) : w2 a b a b = 0 := by unfold w2; ring

theorem w2_bilin (a b a' b' c d r : ℝ) :
    w2 (r * a + a') (r * b + b') c d = r * w2 a b c d + w2 a' b' c d := by unfold w2; ring

theorem w2_example : w2 3 1 1 2 = 5 := by unfold w2; norm_num

/-- f = [[f11, f12], [f21, f22]] acting on column vectors. -/
theorem det_from_wedge (f11 f12 f21 f22 v1 v2 w1 w2' : ℝ) :
    w2 (f11 * v1 + f12 * v2) (f21 * v1 + f22 * v2) (f11 * w1 + f12 * w2') (f21 * w1 + f22 * w2') =
      (f11 * f22 - f12 * f21) * w2 v1 v2 w1 w2' := by
  unfold w2; ring

theorem det_example : w2 2 1 1 3 = 5 ∧ (2 : ℝ) * 3 - 1 * 1 = 5 := by
  unfold w2; constructor <;> norm_num

/-- Coefficients (p12, p13, p23) of u∧v in ℝ³. -/
def p12 (u1 u2 v1 v2 : ℝ) : ℝ := u1 * v2 - u2 * v1

theorem hodge_cross (u1 u2 u3 v1 v2 v3 : ℝ) :
    p12 u2 u3 v2 v3 = u2 * v3 - u3 * v2 ∧ -p12 u1 u3 v1 v3 = u3 * v1 - u1 * v3 ∧
      p12 u1 u2 v1 v2 = u1 * v2 - u2 * v1 := by
  unfold p12
  refine ⟨by ring, by ring, by ring⟩

theorem w3_example :
    p12 1 2 0 1 = 1 ∧ p12 1 0 0 3 = 3 ∧ p12 2 0 1 3 = 6 ∧
      p12 2 0 1 3 = 6 ∧ -p12 1 0 0 3 = -3 ∧ p12 1 2 0 1 = 1 := by
  unfold p12
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- (u∧v)∧w = det[u v w] e₁∧e₂∧e₃, with the determinant expanded along the first row. -/
theorem triple_is_det (u1 u2 u3 v1 v2 v3 w1 w2' w3 : ℝ) :
    p12 u1 u2 v1 v2 * w3 - p12 u1 u3 v1 v3 * w2' + p12 u2 u3 v2 v3 * w1 =
      u1 * (v2 * w3 - v3 * w2') - u2 * (v1 * w3 - v3 * w1) + u3 * (v1 * w2' - v2 * w1) := by
  unfold p12
  ring

theorem triple_example :
    p12 1 2 0 1 * 1 - p12 1 0 0 3 * 0 + p12 2 0 1 3 * 1 = 7 := by
  unfold p12; norm_num

theorem lagrange_identity (u1 u2 u3 v1 v2 v3 : ℝ) :
    p12 u1 u2 v1 v2 ^ 2 + p12 u1 u3 v1 v3 ^ 2 + p12 u2 u3 v2 v3 ^ 2 =
      (u1 ^ 2 + u2 ^ 2 + u3 ^ 2) * (v1 ^ 2 + v2 ^ 2 + v3 ^ 2) - (u1 * v1 + u2 * v2 + u3 * v3) ^ 2 := by
  unfold p12; ring

theorem lagrange_example : (1 : ℝ) ^ 2 + 3 ^ 2 + 6 ^ 2 = 46 ∧ (5 : ℝ) * 10 - 2 ^ 2 = 46 := by
  constructor <;> norm_num

/-- The Plücker relation for a decomposable bivector u∧v in ℝ⁴. -/
theorem plucker (u1 u2 u3 u4 v1 v2 v3 v4 : ℝ) :
    p12 u1 u2 v1 v2 * p12 u3 u4 v3 v4 - p12 u1 u3 v1 v3 * p12 u2 u4 v2 v4 +
      p12 u1 u4 v1 v4 * p12 u2 u3 v2 v3 = 0 := by
  unfold p12; ring

/-- ω = e₁∧e₂ + e₃∧e₄ has p₁₂ = p₃₄ = 1 and all other coefficients 0: it is not of the form u∧v. -/
theorem not_decomposable :
    ¬ ∃ u1 u2 u3 u4 v1 v2 v3 v4 : ℝ,
      p12 u1 u2 v1 v2 = 1 ∧ p12 u3 u4 v3 v4 = 1 ∧ p12 u1 u3 v1 v3 = 0 ∧
        p12 u2 u4 v2 v4 = 0 ∧ p12 u1 u4 v1 v4 = 0 ∧ p12 u2 u3 v2 v3 = 0 := by
  rintro ⟨u1, u2, u3, u4, v1, v2, v3, v4, h12, h34, h13, h24, h14, h23⟩
  have hp := plucker u1 u2 u3 u4 v1 v2 v3 v4
  rw [h12, h34, h13, h24, h14, h23] at hp
  norm_num at hp

theorem dims :
    (Finset.range 4).sum (fun k => Nat.choose 3 k) = 2 ^ 3 ∧
      (Finset.range 5).sum (fun k => Nat.choose 4 k) = 2 ^ 4 ∧
      Nat.choose 4 2 = 6 ∧ Nat.choose 3 2 = 3 := by
  have h3 : (Finset.range 4).sum (fun k => Nat.choose 3 k) = 2 ^ 3 := by
    first | exact Nat.sum_range_choose 3 | decide | rfl
  have h4 : (Finset.range 5).sum (fun k => Nat.choose 4 k) = 2 ^ 4 := by
    first | exact Nat.sum_range_choose 4 | decide | rfl
  exact ⟨h3, h4, by decide, by decide⟩

end

end WikiPhysics.ExteriorAlgebra
