import Mathlib

/-!
# Solid angle — זווית מרחבית

* `cone`: ∫₀^{2π}dφ ∫₀^{θ₀} sin θ dθ = 2π(1 − cos θ₀); `sphere`, `half_space` are the special values.
* `cap_area`: with h = r(1 − cos θ₀), r²Ω = 2πrh.
* `cube_face`: 4·arctan(1/√3) = 2π/3; `girard_octant`: 3·(π/2) − π = π/2;
  `girard_from_lunes`: the lune count 4A+4B+4C = 4π+4Ω gives Ω = A+B+C−π.
* `moon`, `sun`, `eclipse`: numerical values for the entered radii and distances (km): the mean Moon is
  smaller than the mean Sun, and at 356 500 km it is larger.
* `detector`: the detector of the article covers between 1.49% and 1.50% of the sphere.
* `gauss_corner`: (π/6)/(4π) = 1/24. `sphere_dim`: 2π^{3/2}/Γ(3/2) = 4π.
Not checked: the rectangle integral and the van Oosterom–Strackee formula.
No experimental axiom: the astronomical radii and distances are entered as plain numbers.
-/

namespace WikiPhysics.SolidAngle

noncomputable section

open Real

def coneOmega (t : ℝ) : ℝ := 2 * π * (1 - Real.cos t)

theorem cone (t : ℝ) :
    ∫ _p in (0 : ℝ)..(2 * π), (∫ x in (0 : ℝ)..t, Real.sin x) = coneOmega t := by
  rw [integral_sin, intervalIntegral.integral_const, Real.cos_zero, smul_eq_mul]
  unfold coneOmega; ring

theorem sphere : coneOmega π = 4 * π := by
  unfold coneOmega; rw [Real.cos_pi]; ring

theorem half_space : coneOmega (π / 2) = 2 * π := by
  unfold coneOmega; rw [Real.cos_pi_div_two]; ring

theorem cap_area (r t h : ℝ) (hh : h = r * (1 - Real.cos t)) : r ^ 2 * coneOmega t = 2 * π * r * h := by
  unfold coneOmega; rw [hh]; ring

theorem cube_face : 4 * Real.arctan (1 / Real.sqrt 3) = 2 * π / 3 := by
  rw [← Real.tan_pi_div_six, Real.arctan_tan]
  · ring
  · linarith [Real.pi_pos]
  · linarith [Real.pi_pos]

theorem girard_octant : 3 * (π / 2) - π = π / 2 := by ring

theorem girard_from_lunes (A B C W : ℝ) (h : 4 * A + 4 * B + 4 * C = 4 * π + 2 * (2 * W)) :
    W = A + B + C - π := by linarith

/-- Solid angle of a ball of radius R at distance d, divided by 2π. -/
def ball (R d : ℝ) : ℝ := 1 - Real.sqrt (1 - (R / d) ^ 2)

theorem moon : 1.0214e-5 < ball 1737.4 384400 ∧ ball 1737.4 384400 < 1.0215e-5 := by
  have a : Real.sqrt (1 - (1737.4 / 384400) ^ 2) < 1 - 1.0214e-5 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have b : (1 - 1.0215e-5 : ℝ) < Real.sqrt (1 - (1737.4 / 384400) ^ 2) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  unfold ball; constructor <;> linarith

theorem sun : 1.0813e-5 < ball 695700 149597870.7 ∧ ball 695700 149597870.7 < 1.0814e-5 := by
  have a : Real.sqrt (1 - (695700 / 149597870.7) ^ 2) < 1 - 1.0813e-5 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have b : (1 - 1.0814e-5 : ℝ) < Real.sqrt (1 - (695700 / 149597870.7) ^ 2) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  unfold ball; constructor <;> linarith

theorem eclipse :
    ball 1737.4 384400 < ball 695700 149597870.7 ∧ ball 695700 149597870.7 < ball 1737.4 356500 := by
  have a : Real.sqrt (1 - (1737.4 / 356500) ^ 2) < 1 - 1.187e-5 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have m := moon.2
  have s := sun
  have p : 1.187e-5 < ball 1737.4 356500 := by unfold ball; linarith
  constructor <;> linarith [s.1, s.2]

theorem detector :
    (0.0149 : ℝ) < (1 - 10 / Real.sqrt 106.25) / 2 ∧ (1 - 10 / Real.sqrt 106.25) / 2 < 0.0150 := by
  have s1 : (10.3077 : ℝ) < Real.sqrt 106.25 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have s2 : Real.sqrt 106.25 < 10.3078 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have a1 : (0.97013 : ℝ) < 10 / Real.sqrt 106.25 := by
    rw [lt_div_iff₀ (by linarith)]; linarith
  have a2 : 10 / Real.sqrt 106.25 < (0.97015 : ℝ) := by
    rw [div_lt_iff₀ (by linarith)]; linarith
  constructor <;> linarith

theorem gauss_corner : (π / 6) / (4 * π) = 1 / 24 := by
  have := Real.pi_ne_zero
  first | (field_simp; norm_num; done) | (field_simp; done) | (field_simp; ring)

theorem sphere_dim : 2 * (π * Real.sqrt π) / (Real.sqrt π / 2) = 4 * π ∧
    Real.Gamma (3 / 2) = Real.sqrt π / 2 := by
  have h : Real.sqrt π ≠ 0 := by positivity
  constructor
  · rw [div_eq_iff (by positivity)]; ring
  · have e : (3 / 2 : ℝ) = 1 / 2 + 1 := by norm_num
    rw [e, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]; ring

end

end WikiPhysics.SolidAngle
