import WikiPhysics.Basic

/-!
# Homogeneous space (מרחב הומוגני)

* For a transitive action, the map `gH ↦ g o` from the cosets of the stabiliser is well defined and bijective
  (Mathlib's orbit–stabiliser equivalence, plus a direct proof of the injectivity step used in the article).
* Orbit–stabiliser counts for the cube.
* The upper half plane: the matrix that carries `i` to `x + iy`, its determinant, and the stabiliser of `i`.
* Dimension counts: spheres, Grassmannians, maximal number of Killing vectors; the Plücker relation.

**No experimental axiom**: pure mathematics. The dimension formula for Lie-group quotients is used
only as arithmetic; it is not proved here.
* `cosh_axis`: the invariant distance formula on the vertical axis; `distance_example`: 13/4 for i and 3 + 4i. `kasner`: (2/3, 2/3, −1/3) satisfies both vacuum conditions. `dims_spacetime`, `rotation_algebra`: [ξ₁, ξ₂] = ξ₃ for the generators of rotations.
-/

namespace WikiPhysics.HomogeneousSpace

/-- the map `gH ↦ g o` from the cosets of the stabiliser is a bijection when the action is transitive -/
theorem cosets {G X : Type*} [Group G] [MulAction G X] [MulAction.IsPretransitive G X] (o : X) :
    Function.Bijective (MulAction.ofQuotientStabilizer G o) := by
  refine ⟨MulAction.injective_ofQuotientStabilizer G o, fun x => ?_⟩
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G o x
  exact ⟨QuotientGroup.mk g, hg⟩

/-- injectivity: if `g o = g' o` then `g⁻¹ g'` fixes `o` -/
theorem injective_step {G X : Type*} [Group G] [MulAction G X] (o : X) (g g' : G) (h : g • o = g' • o) :
    g⁻¹ * g' ∈ MulAction.stabilizer G o := by
  rw [MulAction.mem_stabilizer_iff, mul_smul, ← h, inv_smul_smul]
/-- well defined: elements of one coset act equally on `o` -/
theorem well_defined {G X : Type*} [Group G] [MulAction G X] (o : X) (g k : G)
    (hk : k ∈ MulAction.stabilizer G o) : (g * k) • o = g • o := by
  rw [mul_smul, MulAction.mem_stabilizer_iff.mp hk]
/-- the stabiliser of `a o` is conjugate to that of `o` -/
theorem conjugate {G X : Type*} [Group G] [MulAction G X] (o : X) (a k : G)
    (hk : k ∈ MulAction.stabilizer G o) : a * k * a⁻¹ ∈ MulAction.stabilizer G (a • o) := by
  rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, inv_smul_smul, MulAction.mem_stabilizer_iff.mp hk]

theorem cube : 8 * 3 = 24 ∧ 6 * 4 = 24 ∧ 12 * 2 = 24 := by norm_num

/-! ## Upper half plane -/

/-- `s = √y`: the matrix `(s, x/s; 0, 1/s)` has determinant 1 -/
theorem det_one (s x : ℝ) (hs : s ≠ 0) : s * (1 / s) - x / s * 0 = 1 := by field_simp; simp
/-- it sends `i` to `x + i s²` -/
theorem moves_i (s x : ℝ) (hs : s ≠ 0) :
    ((s : ℂ) * Complex.I + (x / s : ℝ)) / ((1 / s : ℝ) : ℂ) = (x : ℂ) + ((s ^ 2 : ℝ) : ℂ) * Complex.I := by
  have h : (s : ℂ) ≠ 0 := by exact_mod_cast hs
  push_cast
  rw [div_eq_iff (by simpa using h)]
  field_simp
  ring
/-- fixing `i`: `a i + b = i (c i + d)` in real and imaginary parts, with `ad − bc = 1`, gives a rotation -/
theorem stabiliser_i (a b c d : ℝ) (hre : b = -c) (him : a = d) (hdet : a * d - b * c = 1) :
    a ^ 2 + c ^ 2 = 1 := by subst him; rw [hre] at hdet; linarith
theorem example_point : (3 : ℝ) = 1.5 / 0.5 ∧ (4 : ℝ) = 2 / 0.5 ∧ (2 : ℝ) * 0.5 = 1 := by norm_num

/-! ## Dimensions -/

theorem sphere_dim (n : ℚ) : n * (n - 1) / 2 - (n - 1) * (n - 2) / 2 = n - 1 := by ring
theorem grassmann_dim (n k : ℚ) :
    n * (n - 1) / 2 - k * (k - 1) / 2 - (n - k) * (n - k - 1) / 2 = k * (n - k) := by ring
theorem max_killing (n : ℚ) : n + n * (n - 1) / 2 = n * (n + 1) / 2 := by ring
theorem spacetime : 4 * 5 / 2 = 10 ∧ 3 * 4 / 2 = 6 ∧ 4 + 3 + 3 = 10 := by norm_num
/-- Plücker relation for the 2 × 2 minors of a 2 × 4 matrix -/
theorem pluecker (a1 a2 a3 a4 b1 b2 b3 b4 : ℝ) :
    (a1 * b2 - a2 * b1) * (a3 * b4 - a4 * b3) - (a1 * b3 - a3 * b1) * (a2 * b4 - a4 * b2)
      + (a1 * b4 - a4 * b1) * (a2 * b3 - a3 * b2) = 0 := by ring

theorem cosh_axis (x : ℝ) (hx : x ≠ 0) : 1 + (x - 1) ^ 2 / (2 * x) = (x + 1 / x) / 2 := by
  first | (field_simp; done) | (field_simp; ring)

theorem distance_example : (1 + (3 ^ 2 + (4 - 1) ^ 2) / (2 * 1 * 4) : ℝ) = 13 / 4 := by norm_num

/-- `Im w = Im z/|cz+d|²`: with `ad − bc = 1`, `z = x + iy` -/
theorem imaginary_part (a b c d x y : ℝ) (h : a * d - b * c = 1) :
    (a * y) * (c * x + d) - (a * x + b) * (c * y) = y := by linear_combination y * h

theorem kasner : (2 / 3 + 2 / 3 + -1 / 3 : ℚ) = 1 ∧ ((2 / 3) ^ 2 + (2 / 3) ^ 2 + (-1 / 3) ^ 2 : ℚ) = 1 := by constructor <;> norm_num

theorem dims_spacetime : 10 - 6 = 4 ∧ 3 * (3 + 1) / 2 = 6 := by norm_num

theorem rotation_algebra : (!![0, 0, 0; 0, 0, -1; 0, 1, 0] * !![0, 0, 1; 0, 0, 0; -1, 0, 0] - !![0, 0, 1; 0, 0, 0; -1, 0, 0] * !![0, 0, 0; 0, 0, -1; 0, 1, 0]
    : Matrix (Fin 3) (Fin 3) ℤ) = !![0, -1, 0; 1, 0, 0; 0, 0, 0] := by decide


end WikiPhysics.HomogeneousSpace
