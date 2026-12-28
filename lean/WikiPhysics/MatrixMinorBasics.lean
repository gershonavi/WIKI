import Mathlib

/-!
# Minor (linear algebra) — מינור

No experimental axiom: pure algebra. Determinants are written out explicitly.

* `row_one`, `row_two`, `column_one`: Laplace expansion of a general 3×3 determinant gives the same value along rows and columns.
* `alien`: a row times the cofactors of another row is zero. `adjugate_inverse`: hence A·Cᵀ = det A·I for 3×3, entry by entry.
* `example_matrix`: the cofactors and the value −8. `mathlib_det`: the same value from Mathlib's `Matrix.det`.
* `cauchy_binet_3_2`: for two vectors in space, det(BᵀB) is the sum of the squares of the three minors; `shadow`: 49 + 9 + 25 = 83.
* `sylvester_two`: a x² + 2bxy + c y² > 0 for all (x,y) ≠ 0 iff a > 0 and ac − b² > 0. `springs`, `saddle`, `semidefinite_trap`.
* `cramer`: the worked system. `characteristic`: the coefficients of det(tI − A) are the sums of principal minors (3×3).
* `spanning_trees`: the cofactor of the complete graph on four vertices is 16.
-/

namespace WikiPhysics.MatrixMinorBasics

def det2 (a b c d : ℝ) : ℝ := a * d - b * c

def det3 (a b c d e f g h i : ℝ) : ℝ := a * e * i + b * f * g + c * d * h - c * e * g - b * d * i - a * f * h

theorem row_one (a b c d e f g h i : ℝ) : det3 a b c d e f g h i = a * det2 e f h i - b * det2 d f g i + c * det2 d e g h := by
  unfold det3 det2; ring

theorem row_two (a b c d e f g h i : ℝ) : det3 a b c d e f g h i = -d * det2 b c h i + e * det2 a c g i - f * det2 a b g h := by
  unfold det3 det2; ring

theorem column_one (a b c d e f g h i : ℝ) : det3 a b c d e f g h i = a * det2 e f h i - d * det2 b c h i + g * det2 b c e f := by
  unfold det3 det2; ring

theorem alien (a b c d e f g h i : ℝ) : -a * det2 b c h i + b * det2 a c g i - c * det2 a b g h = 0 := by
  unfold det2; ring

theorem adjugate_inverse (a b c d e f g h i : ℝ) :
    a * det2 e f h i + b * (-det2 d f g i) + c * det2 d e g h = det3 a b c d e f g h i ∧
    d * det2 e f h i + e * (-det2 d f g i) + f * det2 d e g h = 0 ∧
    g * det2 e f h i + h * (-det2 d f g i) + i * det2 d e g h = 0 := by
  unfold det3 det2; refine ⟨by ring, by ring, by ring⟩

theorem example_matrix : det3 1 4 7 3 0 5 (-1) 9 11 = -8 ∧ det2 1 4 (-1) 9 = 13 ∧ det2 0 5 9 11 = -45 ∧ det2 3 5 (-1) 11 = 38 ∧ det2 3 0 (-1) 9 = 27 := by
  unfold det3 det2; refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem mathlib_det (a b c d e f g h i : ℝ) : (Matrix.of ![![a, b, c], ![d, e, f], ![g, h, i]]).det = det3 a b c d e f g h i := by
  rw [Matrix.det_fin_three]
  unfold det3
  simp
  ring

/-- sensitivity of the determinant to the entry b (row 1, column 2) is its cofactor -/
theorem sensitivity (a b c d e f g h i t : ℝ) : det3 a (b + t) c d e f g h i - det3 a b c d e f g h i = t * (-det2 d f g i) := by
  unfold det3 det2; ring

theorem cauchy_binet_3_2 (a b c x y z : ℝ) :
    (a ^ 2 + b ^ 2 + c ^ 2) * (x ^ 2 + y ^ 2 + z ^ 2) - (a * x + b * y + c * z) ^ 2 = det2 a x b y ^ 2 + det2 a x c z ^ 2 + det2 b y c z ^ 2 := by
  unfold det2; ring

theorem shadow : det2 1 2 3 (-1) = -7 ∧ det2 1 2 2 1 = -3 ∧ det2 3 (-1) 2 1 = 5 ∧ ((-7) ^ 2 + (-3) ^ 2 + 5 ^ 2 : ℝ) = 14 * 6 - 1 := by
  unfold det2; refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem sylvester_two (a b c : ℝ) : (∀ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) → 0 < a * x ^ 2 + 2 * b * x * y + c * y ^ 2) ↔ 0 < a ∧ 0 < a * c - b ^ 2 := by
  constructor
  · intro h
    have ha : 0 < a := by have := h 1 0 (Or.inl one_ne_zero); linarith
    have h2 := h (-b) a (Or.inr (ne_of_gt ha))
    have e : a * (-b) ^ 2 + 2 * b * (-b) * a + c * a ^ 2 = a * (a * c - b ^ 2) := by ring
    rw [e] at h2
    exact ⟨ha, (mul_pos_iff_of_pos_left ha).mp h2⟩
  · rintro ⟨ha, hd⟩ x y hxy
    have e : a * (a * x ^ 2 + 2 * b * x * y + c * y ^ 2) = (a * x + b * y) ^ 2 + (a * c - b ^ 2) * y ^ 2 := by ring
    have p : 0 < (a * x + b * y) ^ 2 + (a * c - b ^ 2) * y ^ 2 := by
      by_cases hy : y = 0
      · have hx : x ≠ 0 := by
          rcases hxy with h | h
          · exact h
          · exact absurd hy h
        rw [hy]
        have : 0 < (a * x) ^ 2 := by positivity
        nlinarith
      · have h1 : 0 < (a * c - b ^ 2) * y ^ 2 := by positivity
        have h2 := sq_nonneg (a * x + b * y)
        linarith
    rw [← e] at p
    exact (mul_pos_iff_of_pos_left ha).mp p

theorem springs : (0 : ℝ) < 2 ∧ det2 2 1 1 3 = 5 ∧ det3 2 1 0 1 3 1 0 1 2 = 8 := by
  unfold det3 det2; refine ⟨by norm_num, by norm_num, by norm_num⟩

theorem saddle (x : ℝ) : det2 2 4 4 2 = -12 ∧ x ^ 2 + 4 * x * (-x) + (-x) ^ 2 = -2 * x ^ 2 := by
  unfold det2; constructor
  · norm_num
  · ring

theorem semidefinite_trap : det2 0 0 0 (-1) = 0 ∧ (0 : ℝ) * 1 ^ 2 + (-1) * 1 ^ 2 < 0 := by
  unfold det2; constructor <;> norm_num

theorem cramer : det3 12 4 7 8 0 5 19 9 11 = -8 ∧ det3 1 12 7 3 8 5 (-1) 19 11 = -8 ∧ det3 1 4 12 3 0 8 (-1) 9 19 = -8 := by
  unfold det3; refine ⟨by norm_num, by norm_num, by norm_num⟩

theorem characteristic (a b c d e f g h i t : ℝ) :
    det3 (t - a) (-b) (-c) (-d) (t - e) (-f) (-g) (-h) (t - i) =
      t ^ 3 - (a + e + i) * t ^ 2 + (det2 e f h i + det2 a c g i + det2 a b d e) * t - det3 a b c d e f g h i := by
  unfold det3 det2; ring

theorem spanning_trees : det3 3 (-1) (-1) (-1) 3 (-1) (-1) (-1) 3 = 16 := by unfold det3; norm_num

end WikiPhysics.MatrixMinorBasics
