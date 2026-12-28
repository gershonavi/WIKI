import Mathlib

/-!
# Pseudoscalar — פסאודו-סקלר

* `triple_inversion`: a·(b×c) changes sign when all three vectors are inverted.
* `triple_mirror`: it changes sign under the mirror x → −x.
* `cross_inversion`: (−r)×(−p) = r×p, a pseudovector.
* `example_volume`: the worked vectors give 6 and −6.
* `EB_invariant`: E·B is unchanged by a boost along x, given γ²(1 − v²) = 1.
* `plane_square`: in the 2×2 real model of the plane algebra (e₁e₂)² = −1.
* `meson_parity`: (−1)^(L+1) = −1 for L = 0.
* `maximal_violation_within_error_bar`, `mirror_symmetry_excluded`.

Experimental axiom: ξP in muon decay 1.0027 ± 0.0085 (Beltrami et al. 1987; the published statistical
0.0079 and systematic 0.0030 are combined in quadrature by us; quoted from memory).
-/

namespace WikiPhysics.Pseudoscalar

noncomputable section

/-- scalar triple product in coordinates -/
def tri (a1 a2 a3 b1 b2 b3 c1 c2 c3 : ℝ) : ℝ :=
  a1 * (b2 * c3 - b3 * c2) + a2 * (b3 * c1 - b1 * c3) + a3 * (b1 * c2 - b2 * c1)

theorem triple_inversion (a1 a2 a3 b1 b2 b3 c1 c2 c3 : ℝ) :
    tri (-a1) (-a2) (-a3) (-b1) (-b2) (-b3) (-c1) (-c2) (-c3) =
      -tri a1 a2 a3 b1 b2 b3 c1 c2 c3 := by unfold tri; ring

theorem triple_mirror (a1 a2 a3 b1 b2 b3 c1 c2 c3 : ℝ) :
    tri (-a1) a2 a3 (-b1) b2 b3 (-c1) c2 c3 = -tri a1 a2 a3 b1 b2 b3 c1 c2 c3 := by
  unfold tri; ring

theorem cross_inversion (r1 r2 p1 p2 : ℝ) :
    (-r1) * (-p2) - (-r2) * (-p1) = r1 * p2 - r2 * p1 := by ring

theorem example_volume : tri 1 0 0 1 2 0 0 1 3 = 6 ∧ tri (-1) 0 0 (-1) 2 0 0 1 3 = -6 := by
  unfold tri; constructor <;> norm_num

theorem EB_invariant (Ex Ey Ez Bx By Bz v g : ℝ) (h : g ^ 2 * (1 - v ^ 2) = 1) :
    Ex * Bx + g * (Ey - v * Bz) * (g * (By + v * Ez)) + g * (Ez + v * By) * (g * (Bz - v * Ey))
      = Ex * Bx + Ey * By + Ez * Bz := by
  linear_combination (Ey * By + Ez * Bz) * h

theorem plane_square : (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ) * !![0, 1; -1, 0] = -1 := by
  decide

theorem meson_parity : (-1 : ℤ) ^ (0 + 1) = -1 := by norm_num

axiom xiP : ℝ
/-- muon-decay asymmetry parameter times polarisation: 1.0027 ± 0.0085 -/
axiom xiP_bar : |xiP - 1.0027| ≤ 0.0085

theorem maximal_violation_within_error_bar : |(1 : ℝ) - 1.0027| ≤ 0.0085 := by
  rw [abs_le]; constructor <;> norm_num

/-- a mirror-symmetric law would require the value 0 -/
theorem mirror_symmetry_excluded : xiP ≠ 0 := by
  intro h
  have b := (abs_le.mp xiP_bar).1
  rw [h] at b; norm_num at b

end

end WikiPhysics.Pseudoscalar
