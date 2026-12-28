import Mathlib

/-!
# Universal covering group — חבורת כיסוי אוניברסלית

* `circle_hom`, `circle_kernel`: x ↦ e^{ix} is a homomorphism, trivial at 2πn.
* `half_angle`: e^{iθ/2}·w·e^{iθ/2} = e^{iθ}·w, the action of diag(e^{−iθ/2}, e^{iθ/2}) on x + iy.
* `double_cover`: U and −U act identically on w.
* `full_turn`, `two_turns`: e^{iπ} = −1 and e^{2πi} = 1.
* `det_X`: −det of the 2×2 matrix of a vector is its squared length.
* `sphere_three`: |a|² + |b|² written through four real numbers.
* `field_needed`: 4π·2200/(1.832e8·0.02) lies between 7.5e-3 and 7.6e-3 T.
* `period_within_error_bar`: 720° is inside the measured interval, and `period_360_excluded`.

Experimental axiom: 4π-periodicity of neutrons, period 704° ± 38° (Rauch et al. 1975, published bar,
quoted from memory). The general construction by paths and the topology of the groups are not formalised.
-/

namespace WikiPhysics.UniversalCoveringGroup

noncomputable section

open Complex

theorem circle_hom (x y : ℝ) :
    Complex.exp ((x + y : ℝ) * I) = Complex.exp (x * I) * Complex.exp (y * I) := by
  rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem circle_kernel (n : ℤ) : Complex.exp (n * (2 * Real.pi * I)) = 1 :=
  Complex.exp_int_mul_two_pi_mul_I n

theorem half_angle (t : ℝ) (w : ℂ) :
    Complex.exp (t / 2 * I) * w * Complex.exp (t / 2 * I) = Complex.exp (t * I) * w := by
  have h : Complex.exp (t * I) = Complex.exp (t / 2 * I) * Complex.exp (t / 2 * I) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [h]; ring

theorem double_cover (u w : ℂ) : (-u) * w * (-u) = u * w * u := by ring

theorem full_turn : Complex.exp (Real.pi * I) = -1 := Complex.exp_pi_mul_I

theorem two_turns : Complex.exp (2 * Real.pi * I) = 1 := Complex.exp_two_pi_mul_I

theorem det_X (x y z : ℂ) : -(z * (-z) - (x - y * I) * (x + y * I)) = x ^ 2 + y ^ 2 + z ^ 2 := by
  have h : I ^ 2 = -1 := Complex.I_sq
  linear_combination (-(y ^ 2)) * h

theorem sphere_three (a b : ℂ) :
    Complex.normSq a + Complex.normSq b = a.re ^ 2 + a.im ^ 2 + b.re ^ 2 + b.im ^ 2 := by
  rw [Complex.normSq_apply, Complex.normSq_apply]; ring

theorem field_needed : (7.5e-3 : ℝ) < 4 * Real.pi * 2200 / (1.832e8 * 0.02) ∧
    4 * Real.pi * 2200 / (1.832e8 * 0.02) < (7.6e-3 : ℝ) := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith

axiom period : ℝ
/-- measured period of the neutron interference in degrees: 704 ± 38 -/
axiom period_bar : |period - 704| ≤ 38

theorem period_within_error_bar : |(720 : ℝ) - 704| ≤ 38 := by
  rw [abs_le]; constructor <;> norm_num

theorem period_360_excluded : period ≠ 360 := by
  intro h
  have b := (abs_le.mp period_bar).1
  rw [h] at b; norm_num at b

end

end WikiPhysics.UniversalCoveringGroup
