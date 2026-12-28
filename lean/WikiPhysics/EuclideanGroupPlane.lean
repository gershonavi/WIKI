import WikiPhysics.Basic

/-!
# Euclidean group (החבורה האוקלידית)

**No experimental axiom:** the subject is mathematical.

The plane is treated as ℂ; direct isometries are `z ↦ a z + b`, indirect ones `z ↦ a z̄ + b`, with `a ā = 1`.
* `direct_isometry`, `indirect_isometry`: both preserve distances; `compose`, `order_matters`;
* `centre`: a direct isometry with `a ≠ 1` has exactly one fixed point, `b/(1−a)`; `quarter_turn`: the example `1 + i`;
* `glide_squared`: an indirect isometry applied twice is a translation;
* `two_reflections_translate`: reflections in two parallel lines;
* `translations_normal`: conjugating a translation gives a translation;
* `polarization`: distances determine scalar products;
* `crystal_restriction`: if `2 cos θ` is an integer it is one of −2, …, 2; `no_fivefold`: the golden value is not an integer;
* `dof`: 3 and 6 parameters.

Not checked: that every isometry has this form, the three-dimensional classification, the space-group counts.
* `about_centre` (a conjugated rotation fixes the new centre), `orbit_mean` (worked orbit), `mean_preserved` (affine maps keep averages), `glide_example`,
* `mirror_example`, `two_mirrors_rotate`, `arm`, `sphere_gap` (12 km = L³/(2R²) to leading order).
-/

namespace WikiPhysics.EuclideanGroupPlane

open Complex

def direct (a b z : ℂ) : ℂ := a * z + b
def indirect (a b z : ℂ) : ℂ := a * (starRingEnd ℂ) z + b

theorem direct_isometry (a b z w : ℂ) (ha : ‖a‖ = 1) : ‖direct a b z - direct a b w‖ = ‖z - w‖ := by
  have h : direct a b z - direct a b w = a * (z - w) := by unfold direct; ring
  rw [h, norm_mul, ha, one_mul]

theorem indirect_isometry (a b z w : ℂ) (ha : ‖a‖ = 1) : ‖indirect a b z - indirect a b w‖ = ‖z - w‖ := by
  have h : indirect a b z - indirect a b w = a * (starRingEnd ℂ) (z - w) := by
    unfold indirect; rw [map_sub]; ring
  rw [h, norm_mul, ha, one_mul, Complex.norm_conj]

theorem compose (a b c d z : ℂ) : direct a b (direct c d z) = direct (a * c) (a * d + b) z := by
  unfold direct; ring

/-- quarter turn and step of 2, in the two orders, applied to the origin -/
theorem order_matters : direct 1 2 (direct I 0 0) = 2 ∧ direct I 0 (direct 1 2 0) = 2 * I := by
  unfold direct; constructor <;> ring

theorem centre (a b z : ℂ) (ha : a ≠ 1) : direct a b z = z ↔ z = b / (1 - a) := by
  have h : 1 - a ≠ 0 := sub_ne_zero.2 (Ne.symm ha)
  unfold direct
  rw [eq_div_iff h]
  constructor
  · intro h1; linear_combination -h1
  · intro h1; linear_combination -h1

theorem quarter_turn : direct I 2 (1 + I) = 1 + I := by
  unfold direct
  linear_combination Complex.I_mul_I

theorem glide_squared (a b z : ℂ) (ha : a * (starRingEnd ℂ) a = 1) :
    indirect a b (indirect a b z) = z + (a * (starRingEnd ℂ) b + b) := by
  unfold indirect
  rw [map_add, map_mul, Complex.conj_conj]
  linear_combination z * ha

/-- reflection in the vertical line `Re z = d` is `z ↦ −z̄ + 2d` -/
theorem two_reflections_translate (d e : ℝ) (z : ℂ) :
    indirect (-1) (2 * e) (indirect (-1) (2 * d) z) = z + 2 * (e - d) := by
  unfold indirect
  have h2 : (starRingEnd ℂ) (2 : ℂ) = 2 := Complex.conj_ofNat 2
  simp only [map_add, map_mul, map_neg, map_one, Complex.conj_conj, Complex.conj_ofReal, h2]
  ring

theorem translations_normal (a a' t z : ℂ) (h : a * a' = 1) :
    direct a 0 (direct 1 t (direct a' 0 z)) = direct 1 (a * t) z := by
  unfold direct
  linear_combination z * h

theorem polarization (x1 x2 y1 y2 : ℝ) :
    2 * (x1 * y1 + x2 * y2) = (x1 ^ 2 + x2 ^ 2) + (y1 ^ 2 + y2 ^ 2) - ((x1 - y1) ^ 2 + (x2 - y2) ^ 2) := by ring

theorem crystal_restriction (t : ℝ) (k : ℤ) (h : 2 * Real.cos t = k) : -2 ≤ k ∧ k ≤ 2 := by
  have h1 := Real.neg_one_le_cos t
  have h2 := Real.cos_le_one t
  constructor
  · have : (-2 : ℝ) ≤ k := by rw [← h]; linarith
    exact_mod_cast this
  · have : (k : ℝ) ≤ 2 := by rw [← h]; linarith
    exact_mod_cast this

/-- `x = 2 cos 72°` satisfies `x² + x = 1` with `0 < x`; no integer does -/
theorem no_fivefold (k : ℤ) (h : k ^ 2 + k = 1) : False := by
  have h1 : k < 1 ∨ 1 ≤ k := lt_or_ge k 1
  rcases h1 with h1 | h1
  · have h2 : k ≤ -2 ∨ -2 < k := le_or_gt k (-2)
    rcases h2 with h2 | h2
    · nlinarith
    · have : k = -1 ∨ k = 0 := by omega
      rcases this with rfl | rfl <;> norm_num at h
  · nlinarith

theorem dof : 2 * (2 + 1) / 2 = 3 ∧ 3 * (3 + 1) / 2 = 6 := by constructor <;> norm_num

theorem about_centre (a c z : ℂ) : a * (z - c) + c = direct a ((1 - a) * c) z := by unfold direct; ring
theorem mean_preserved (a b z1 z2 z3 z4 : ℂ) :
    (direct a b z1 + direct a b z2 + direct a b z3 + direct a b z4) / 4 = direct a b ((z1 + z2 + z3 + z4) / 4) := by
  unfold direct; ring
theorem orbit_mean : ((3 + I) + (1 + 3 * I) + (-1 + I) + (1 - I)) / 4 = 1 + I := by ring
theorem glide_example : (2 + 2 * I) + (starRingEnd ℂ) (2 + 2 * I) = 4 := by
  simp only [map_add, map_mul, Complex.conj_I, map_ofNat]; ring
theorem mirror_example : 2 * I + (starRingEnd ℂ) (2 * I) = 0 := by
  simp only [map_mul, Complex.conj_I, map_ofNat]; ring
theorem two_mirrors_rotate (u z : ℂ) : u * (starRingEnd ℂ) ((starRingEnd ℂ) z) = u * z := by
  rw [Complex.conj_conj]
theorem arm : I * (-I * (0 + 1) + 1) = 1 + I ∧ I * (-I) = 1 := by
  have h : I * I = -1 := Complex.I_mul_I
  constructor
  · linear_combination -h
  · linear_combination -h
theorem sphere_gap : |(1000 ^ 3 / (2 * 6371 ^ 2) : ℝ) - 12.3| < 0.1 := by rw [abs_lt]; constructor <;> norm_num


end WikiPhysics.EuclideanGroupPlane
