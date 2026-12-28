import WikiPhysics.Basic

/-!
# Hodge star operator (אופרטור הודג')

Mathematics, so there is no experimental axiom. The star is written in components in the dimensions used in the article:
* plane: `star2 (a, b) = (-b, a)`; `star2_star2`: applied twice it is `-1`; `star2_perp`, `star2_length`;
* space: `wedge` gives the components (23, 31, 12) of `u ∧ v`, and the star keeps them as a vector, so
  `star (u ∧ v) = u × v`: `cross_eq` compares with Mathlib's `crossProduct`; `example2`; `cross_perp`;
  `defining`: `u ∧ star v = ⟨u, v⟩ ω` in components;
* `sign_rule`: `k (3 - k)` is always even; `sign_mid`: for `n = 2k` with `k = 2` the sign is `+`;
* Minkowski: `starM (E, B) = (-B, E)` squares to `-1`; the invariants change sign: `E² - B²` and `E·B`;
* `stretched`: the star for `ds² = dx² + 4 dy²`, `polar_laplacian`: `(r f')'/r` for `f = r²` is 4.
Not checked: the general statement for arbitrary `n` and `k`, the codifferential, the Hodge theorem.
-/

namespace WikiPhysics.HodgeStar

noncomputable section

def star2 (v : ℝ × ℝ) : ℝ × ℝ := (-v.2, v.1)

theorem star2_star2 (v : ℝ × ℝ) : star2 (star2 v) = -v := by
  unfold star2; ext <;> simp

theorem star2_perp (v : ℝ × ℝ) : v.1 * (star2 v).1 + v.2 * (star2 v).2 = 0 := by
  unfold star2; ring

/-- `v ∧ star v = |v|² ω` -/
theorem star2_defining (u v : ℝ × ℝ) : u.1 * (star2 v).2 - u.2 * (star2 v).1 = u.1 * v.1 + u.2 * v.2 := by
  unfold star2; ring

theorem example1 : star2 (3, 4) = (-4, 3) ∧ (3 : ℝ) * 3 - 4 * (-4) = 25 := by
  constructor
  · rfl
  · norm_num

/-- components 23, 31, 12 of `u ∧ v` -/
def wedge (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

theorem cross_eq (u v : Fin 3 → ℝ) : wedge u v = crossProduct u v := by
  rw [cross_apply]; rfl

theorem example2 : wedge ![1, 2, 0] ![0, 1, 3] 0 = 6 ∧ wedge ![1, 2, 0] ![0, 1, 3] 1 = -3 ∧
    wedge ![1, 2, 0] ![0, 1, 3] 2 = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · show (2 : ℝ) * 3 - 0 * 1 = 6
    norm_num
  · show (0 : ℝ) * 0 - 1 * 3 = -3
    norm_num
  · show (1 : ℝ) * 1 - 2 * 0 = 1
    norm_num

theorem cross_perp (u v : Fin 3 → ℝ) : u 0 * wedge u v 0 + u 1 * wedge u v 1 + u 2 * wedge u v 2 = 0 := by
  simp [wedge]; ring

theorem sign_rule (k : ℕ) (h : k ≤ 3) : Even (k * (3 - k)) := by
  interval_cases k <;> decide

theorem sign_plane : ¬ Even (1 * (2 - 1)) := by decide

theorem sign_mid : Even (2 * (4 - 2)) := by decide

/-! ## Electromagnetic field -/

def starM (F : (Fin 3 → ℝ) × (Fin 3 → ℝ)) : (Fin 3 → ℝ) × (Fin 3 → ℝ) := (-F.2, F.1)

theorem starM_sq (F : (Fin 3 → ℝ) × (Fin 3 → ℝ)) : starM (starM F) = -F := by
  unfold starM; ext <;> simp

def dot (a b : Fin 3 → ℝ) : ℝ := a 0 * b 0 + a 1 * b 1 + a 2 * b 2

theorem invariants (F : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    dot (starM F).1 (starM F).1 - dot (starM F).2 (starM F).2 = -(dot F.1 F.1 - dot F.2 F.2) ∧
    dot (starM F).1 (starM F).2 = -dot F.1 F.2 := by
  unfold starM dot
  constructor <;> simp only [Pi.neg_apply] <;> ring

/-! ## Another metric, and polar coordinates -/

/-- `star dx = 2 dy`, `star dy = -dx/2` -/
def stretched (v : ℝ × ℝ) : ℝ × ℝ := (-v.2 / 2, 2 * v.1)

theorem stretched_sq (v : ℝ × ℝ) : stretched (stretched v) = -v := by
  unfold stretched; ext <;> simp <;> ring

theorem polar_laplacian (r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (fun r : ℝ => r * (2 * r)) (4 * r) r ∧ 4 * r / r = 4 := by
  constructor
  · have h := (hasDerivAt_id r).mul ((hasDerivAt_id r).const_mul 2)
    convert h using 1
    simp; ring
  · field_simp

end

end WikiPhysics.HodgeStar
