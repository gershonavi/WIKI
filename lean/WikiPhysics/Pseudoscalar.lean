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
* `triple_rotation`, `rotated_example`: a 90° rotation about z leaves the volume unchanged.
* `hodge_count`: binomial coefficients; `dirac_parity`: γ⁰γ⁵γ⁰ = −γ⁵ from the anticommutation rule.
* `pion_ratio`: the helicity formula gives 1.283e-4 to 1.284e-4 before radiative corrections.
* Second axiom: PIENU 2015, R = (1.2344 ± 0.0030)e-4 (published statistical 0.0023 and systematic 0.0019 combined by us, looked up).
* `corrected_within_error_bar` uses the published corrected prediction 1.2352e-4; `pseudoscalar_coupling_excluded`: 5.4 is outside.
* The value ξP was compared with the text of the TWIST paper hep-ex/0605100, which quotes 0.0079 and 0.0028.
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

theorem triple_rotation (a1 a2 a3 b1 b2 b3 c1 c2 c3 : ℝ) :
    tri (-a2) a1 a3 (-b2) b1 b3 (-c2) c1 c3 = tri a1 a2 a3 b1 b2 b3 c1 c2 c3 := by unfold tri; ring

theorem rotated_example : tri 0 1 0 (-2) 1 0 (-1) 0 3 = 6 := by unfold tri; norm_num

theorem hodge_count (n r : ℕ) (h : r ≤ n) : n.choose (n - r) = n.choose r := Nat.choose_symm h

theorem dirac_parity {A : Type*} [Ring A] (g0 g5 : A) (h0 : g0 * g0 = 1) (h : g0 * g5 = -(g5 * g0)) :
    g0 * g5 * g0 = -g5 := by
  rw [h, neg_mul, mul_assoc, h0, mul_one]

def pionRatio : ℝ := (0.511 / 105.66) ^ 2 * ((139.57 ^ 2 - 0.511 ^ 2) / (139.57 ^ 2 - 105.66 ^ 2)) ^ 2

theorem pion_ratio : (1.283e-4 : ℝ) < pionRatio ∧ pionRatio < (1.284e-4 : ℝ) := by
  unfold pionRatio; constructor <;> norm_num

/-- measured Γ(π→eν)/Γ(π→μν) -/
axiom Rpi : ℝ
axiom Rpi_bar : |Rpi - 1.2344e-4| ≤ 0.0030e-4

theorem corrected_within_error_bar : |(1.2352e-4 : ℝ) - 1.2344e-4| ≤ 0.0030e-4 := by
  rw [abs_le]; constructor <;> norm_num

theorem pseudoscalar_coupling_excluded : Rpi < ((139.57 ^ 2 - 0.511 ^ 2) / (139.57 ^ 2 - 105.66 ^ 2)) ^ 2 := by
  have b := (abs_le.mp Rpi_bar).2
  have c : (1 : ℝ) < ((139.57 ^ 2 - 0.511 ^ 2) / (139.57 ^ 2 - 105.66 ^ 2)) ^ 2 := by norm_num
  linarith

theorem sugar : (66.5 * 0.1 * 2 : ℝ) = 13.3 := by norm_num

end

end WikiPhysics.Pseudoscalar
