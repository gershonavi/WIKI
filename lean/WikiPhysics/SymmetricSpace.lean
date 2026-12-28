import Mathlib

/-!
# Symmetric space — מרחב סימטרי

* `sphere_reflection_unit`, `sphere_reflection_distance`: the map
  q ↦ 2(p·q)p − q on the unit 2-sphere, in coordinates.
* `two_reflections`: reflecting in 0 and then in d is the translation by 2d.
* `odd_tensor_vanishes`: T = −T forces T = 0, the step behind ∇R = 0.
* `sphere_curvature`, `hyperbolic_curvature`: the double bracket −[[X,Y],Y] with the structure constants
  of so(3) and so(2,1), giving +1 and −1.
* `dimensions`: S², SU(3)/SO(3), de Sitter, pions, E7/SU(8).

No experimental axiom: the subject is mathematical. Cartan's classification and the general theorem
that symmetric spaces are quotients G/K are quoted, not proved.
-/

namespace WikiPhysics.SymmetricSpace

noncomputable section

def dot (a b : ℝ × ℝ × ℝ) : ℝ := a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2

/-- geodesic reflection of the unit sphere through p -/
def refl (p q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (2 * dot p q * p.1 - q.1, 2 * dot p q * p.2.1 - q.2.1, 2 * dot p q * p.2.2 - q.2.2)

theorem dot_refl (p q : ℝ × ℝ × ℝ) (hp : dot p p = 1) : dot p (refl p q) = dot p q := by
  have e : dot p (refl p q) = 2 * dot p q * dot p p - dot p q := by
    simp only [dot, refl]; ring
  rw [e, hp]; ring

theorem sphere_reflection_unit (p q : ℝ × ℝ × ℝ) (hp : dot p p = 1) (hq : dot q q = 1) :
    dot (refl p q) (refl p q) = 1 := by
  have e : dot (refl p q) (refl p q)
      = 4 * dot p q ^ 2 * dot p p - 4 * dot p q ^ 2 + dot q q := by
    simp only [dot, refl]; ring
  rw [e, hp, hq]; ring

/-- the reflection preserves the inner product of any two points -/
theorem sphere_reflection_distance (p q r : ℝ × ℝ × ℝ) (hp : dot p p = 1) :
    dot (refl p q) (refl p r) = dot q r := by
  have e : dot (refl p q) (refl p r)
      = 4 * dot p q * dot p r * dot p p - 4 * dot p q * dot p r + dot q r := by
    simp only [dot, refl]; ring
  rw [e, hp]; ring

theorem two_reflections (t d : ℝ) : 2 * d - (2 * 0 - t) = t + 2 * d := by ring

theorem odd_tensor_vanishes (T : ℝ) (h : T = -T) : T = 0 := by linarith

/-- triples are coefficients of (X, Y, H); bracket with [X,Y] = s H, [H,X] = Y, [Y,H] = X -/
def br (s : ℝ) (a b : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (a.2.1 * b.2.2 - a.2.2 * b.2.1, a.2.2 * b.1 - a.1 * b.2.2, s * (a.1 * b.2.1 - a.2.1 * b.1))

/-- X-component of −[[X,Y],Y] -/
def curv (s : ℝ) : ℝ := -(br s (br s (1, 0, 0) (0, 1, 0)) (0, 1, 0)).1

theorem curvature_eq (s : ℝ) : curv s = s := by simp only [curv, br]; ring

theorem sphere_curvature : curv 1 = 1 := curvature_eq 1

theorem hyperbolic_curvature : curv (-1) = -1 := curvature_eq (-1)

theorem dimensions : 3 - 1 = 2 ∧ 8 - 3 = 5 ∧ (3 - 1) * (3 + 2) / 2 = 5 ∧ 10 - 6 = 4 ∧
    6 - 3 = 3 ∧ 133 - 63 = 70 := by norm_num

end

end WikiPhysics.SymmetricSpace
