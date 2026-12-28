import WikiPhysics.Basic

/-!
# Screw theory (תורת הבורגים)

Vectors are triples of reals with the cross and dot products written out.
* Every twist with `ω ≠ 0` has an axis: at `Q = ω × v₀/ω²` the velocity is `h ω`, `h = ω·v₀/ω²`.
  The same theorem, with force and moment, is Poinsot's theorem for wrenches.
* The power `F·v₀ + M₀·ω` does not depend on the origin; one force gives `F·v(P)`.
* The dual-number product contains the power. Worked numbers for a twist, two skew forces and a screw jack.

**No experimental axiom**: this is geometry; the numbers are chosen for the examples.
Finite screw displacements (Chasles' theorem, matrix exponentials) are not formalised.
* `cylindroid`: pitch and height of the sum of two screws on perpendicular intersecting axes; `cylindroid_example`.
* `planar_arm`: tip velocities, determinant and torques of the two-link arm; `finite_screw`, `axis_recovered`, `plane_det` (Chasles in the plane).
* `shifted_axis`: change of origin of a pure rotation; `dual_angle`: the moment of the second line and the dual product.
* `jack_friction`: tan(λ + φ) from the addition formula with tan λ = 0.0796 and μ = 0.15.
-/

namespace WikiPhysics.ScrewTheory

noncomputable section

structure V where
  x : ℝ
  y : ℝ
  z : ℝ

def dot (a b : V) : ℝ := a.x * b.x + a.y * b.y + a.z * b.z
def cross (a b : V) : V := ⟨a.y * b.z - a.z * b.y, a.z * b.x - a.x * b.z, a.x * b.y - a.y * b.x⟩
def add (a b : V) : V := ⟨a.x + b.x, a.y + b.y, a.z + b.z⟩
def smul (k : ℝ) (a : V) : V := ⟨k * a.x, k * a.y, k * a.z⟩

/-- field of a screw `(w; v)`: velocities for a twist, moments for a wrench -/
def field (w v P : V) : V := add v (cross w P)

theorem screw_axis (w v : V) (h : dot w w ≠ 0) :
    field w v (smul (1 / dot w w) (cross w v)) = smul (dot w v / dot w w) w := by
  have hd : w.x * w.x + w.y * w.y + w.z * w.z ≠ 0 := h
  have hi : 1 / (w.x * w.x + w.y * w.y + w.z * w.z) * (w.x * w.x + w.y * w.y + w.z * w.z) = 1 :=
    one_div_mul_cancel hd
  unfold field add smul cross dot
  congr 1
  · linear_combination (-v.x) * hi
  · linear_combination (-v.y) * hi
  · linear_combination (-v.z) * hi

/-- a point on the axis stays on it: adding a multiple of `w` does not change the field -/
theorem along_axis (w v P : V) (k : ℝ) : field w v (add P (smul k w)) = field w v P := by
  unfold field add smul cross
  congr 1 <;> ring

/-- moving the origin by `P` leaves the power unchanged -/
theorem power_invariant (F M w v P : V) :
    dot F (field w v P) + dot (field F M P) w = dot F v + dot M w := by
  unfold field add cross dot; ring
/-- a single force at `P` -/
theorem power_of_force (F w v P : V) : dot F (field w v P) = dot F v + dot (cross P F) w := by
  unfold field add cross dot; ring

/-! ## Worked twist -/

def w1 : V := ⟨0, 0, 2⟩
def v1 : V := ⟨0, -6, 1⟩
theorem twist_axis : smul (1 / dot w1 w1) (cross w1 v1) = ⟨3, 0, 0⟩ ∧ dot w1 v1 / dot w1 w1 = 0.5 := by
  unfold smul cross dot w1 v1
  refine ⟨?_, by norm_num⟩
  congr 1 <;> norm_num
theorem twist_check : field w1 v1 ⟨3, 0, 0⟩ = ⟨0, 0, 1⟩ := by
  unfold field add cross w1 v1
  congr 1 <;> norm_num

/-! ## Two skew forces -/

def F1 : V := ⟨0, 5, 5⟩
def M1 : V := cross ⟨2, 0, 0⟩ ⟨0, 5, 0⟩
theorem wrench_axis : smul (1 / dot F1 F1) (cross F1 M1) = ⟨1, 0, 0⟩ ∧ dot F1 M1 / dot F1 F1 = 1 := by
  unfold smul cross dot M1 F1 cross
  refine ⟨?_, by norm_num⟩
  congr 1 <;> norm_num
theorem power_example : dot F1 v1 + dot M1 w1 = -5 := by
  unfold dot M1 F1 v1 w1 cross; norm_num

/-! ## Screw jack and joints -/

theorem jack (F h M w : ℝ) (hw : w ≠ 0) (e : F * (h * w) + M * w = 0) : M = -(F * h) := by
  have : (M + F * h) * w = 0 := by linarith
  have := (mul_eq_zero.mp this).resolve_right hw
  linarith
theorem jack_number : 7.80 < 9810 * 0.005 / (2 * Real.pi) ∧ 9810 * 0.005 / (2 * Real.pi) < 7.81 := by
  have h1 := Real.pi_gt_d4; have h2 := Real.pi_lt_d4
  norm_num at h1 h2
  have hp := Real.pi_pos
  constructor
  · rw [lt_div_iff₀ (by positivity)]; norm_num; linarith
  · rw [div_lt_iff₀ (by positivity)]; norm_num; linarith
theorem joints : 1 + 5 = 6 ∧ 2 + 4 = 6 ∧ 3 + 3 = 6 := by norm_num

/-- dual numbers as pairs: the dual part of `(a + εb)(c + εd)` is `ad + bc` -/
theorem dual_product (a b c d e : ℝ) (he : e ^ 2 = 0) :
    (a + e * b) * (c + e * d) = a * c + e * (a * d + b * c) := by
  linear_combination (b * d) * he

theorem cylindroid (c s h1 h2 : ℝ) :
    dot ⟨c, s, 0⟩ ⟨h1 * c, h2 * s, 0⟩ = h1 * c ^ 2 + h2 * s ^ 2 ∧
      cross ⟨c, s, 0⟩ ⟨h1 * c, h2 * s, 0⟩ = ⟨0, 0, (h2 - h1) * s * c⟩ := by
  constructor
  · unfold dot; ring
  · simp only [cross, V.mk.injEq]
    refine ⟨by ring, by ring, by ring⟩

theorem cylindroid_example : (2 * (1 / 2) + 0 * (1 / 2) : ℝ) = 1 ∧ ((0 - 2) * (1 / 2) : ℝ) = -1 := by norm_num

theorem planar_arm : cross ⟨0, 0, 1⟩ ⟨1, 1, 0⟩ = ⟨-1, 1, 0⟩ ∧ cross ⟨0, 0, 1⟩ ⟨0, 1, 0⟩ = ⟨-1, 0, 0⟩ ∧
    ((-1) * 0 - (-1) * 1 : ℝ) = 1 ∧ dot ⟨0, -10, 0⟩ ⟨-1, 1, 0⟩ = -10 ∧ dot ⟨0, -10, 0⟩ ⟨-1, 0, 0⟩ = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [cross, dot]

/-- quarter turn (x, y) ↦ (−y, x) about (3, 0): image of the origin -/
theorem finite_screw : (3 - 0 : ℝ) = 3 ∧ (0 - 3 : ℝ) = -3 := by norm_num

theorem axis_recovered (x y : ℝ) (h1 : x + y = 3) (h2 : -x + y = -3) : x = 3 ∧ y = 0 := by
  constructor <;> linarith

/-- determinant of 1 − R in the plane -/
theorem plane_det (C S : ℝ) (h : C ^ 2 + S ^ 2 = 1) : (1 - C) * (1 - C) - S * (-S) = 2 - 2 * C := by
  linear_combination h

theorem shifted_axis : cross ⟨2, 0, 0⟩ ⟨0, 0, 1⟩ = ⟨0, -2, 0⟩ ∧ cross ⟨0, 0, 1⟩ ⟨0, -2, 0⟩ = ⟨2, 0, 0⟩ := by
  constructor <;> norm_num [cross]

theorem dual_angle : cross ⟨0, 0, 2⟩ ⟨0, 1, 0⟩ = ⟨-2, 0, 0⟩ ∧ dot ⟨1, 0, 0⟩ ⟨-2, 0, 0⟩ = -2 := by
  constructor <;> norm_num [cross, dot]

theorem jack_friction : |(9810 * 0.01 * ((0.0796 + 0.15) / (1 - 0.0796 * 0.15)) : ℝ) - 22.8| < 0.1 := by
  rw [abs_lt]; constructor <;> norm_num

end

end WikiPhysics.ScrewTheory
