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
looked up). The general construction by paths and the topology of the groups are not formalised.
* `two_quarter_turns`, `cube_is_minus_one`: quaternions, (1+k)(1+i)/2 = (1+i+j+k)/2, whose cube is −1.
* `un_kernel`: e^{ix}·e^{−ix} = 1 and e^{−2πik} = 1, the kernel of SU(n)×ℝ → U(n).
* `boost_example`, `boost_interval`: the diagonal element of SL(2,ℂ).
* `expected_field_path`: 4πv/γ lies in the measured 144 ± 8 G·cm (published bar, Rauch et al. 1975, looked up), 2πv/γ does not.
* `spin_three_half`: e^{−3πi} = −1.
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

/-- product of quaternions (a, b, c, d) = a + b i + c j + d k -/
def qmul (p q : ℚ × ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ × ℚ :=
  (p.1 * q.1 - p.2.1 * q.2.1 - p.2.2.1 * q.2.2.1 - p.2.2.2 * q.2.2.2,
   p.1 * q.2.1 + p.2.1 * q.1 + p.2.2.1 * q.2.2.2 - p.2.2.2 * q.2.2.1,
   p.1 * q.2.2.1 - p.2.1 * q.2.2.2 + p.2.2.1 * q.1 + p.2.2.2 * q.2.1,
   p.1 * q.2.2.2 + p.2.1 * q.2.2.1 - p.2.2.1 * q.2.1 + p.2.2.2 * q.1)

theorem two_quarter_turns : qmul (1, 0, 0, 1) (1, 1, 0, 0) = (1, 1, 1, 1) := by
  norm_num [qmul]

theorem cube_is_minus_one :
    qmul (qmul (1/2, 1/2, 1/2, 1/2) (1/2, 1/2, 1/2, 1/2)) (1/2, 1/2, 1/2, 1/2) = (-1, 0, 0, 0) := by
  norm_num [qmul]

theorem un_kernel (k : ℤ) (x : ℂ) : Complex.exp (x * I) * Complex.exp (-(x * I)) = 1 ∧
    Complex.exp (-(k * (2 * Real.pi * I))) = 1 := by
  constructor
  · rw [← Complex.exp_add]; simp
  · rw [Complex.exp_neg, Complex.exp_int_mul_two_pi_mul_I]; simp

theorem boost_interval (t z a : ℝ) (h : a ≠ 0) : (a * (t + z)) * (a⁻¹ * (t - z)) = t ^ 2 - z ^ 2 := by
  field_simp; ring

theorem boost_example : ((2 : ℝ) + 1 / 2) / 2 = 1.25 ∧ ((2 : ℝ) - 1 / 2) / 2 = 0.75 ∧ (0.75 / 1.25 : ℝ) = 0.6 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

/-- measured field-path period, G·cm -/
axiom BL : ℝ
/-- 144 ± 8 (published bar) -/
axiom BL_bar : |BL - 144| ≤ 8

def BLtheory (turns : ℝ) : ℝ := turns * (2 * Real.pi) * 2174 / 1.832e8 * 1e6

theorem expected_field_path : |BLtheory 2 - 144| ≤ 8 ∧ BL ≠ BLtheory 1 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  constructor
  · unfold BLtheory
    rw [abs_le]; constructor
    · have : (2 : ℝ) * (2 * Real.pi) * 2174 / 1.832e8 * 1e6 = Real.pi * (8696 * 1e6 / 1.832e8) := by ring
      rw [this]; norm_num; linarith
    · have : (2 : ℝ) * (2 * Real.pi) * 2174 / 1.832e8 * 1e6 = Real.pi * (8696 * 1e6 / 1.832e8) := by ring
      rw [this]; norm_num; linarith
  · intro h
    have b := (abs_le.mp BL_bar).1
    rw [h] at b
    unfold BLtheory at b
    have e : (1 : ℝ) * (2 * Real.pi) * 2174 / 1.832e8 * 1e6 = Real.pi * (4348 * 1e6 / 1.832e8) := by ring
    rw [e] at b
    norm_num at b
    linarith

theorem spin_three_half : Complex.exp (-(3 * (Real.pi * I))) = -1 := by
  have h : -(3 * (Real.pi * I)) = Real.pi * I + ((-2 : ℤ) : ℂ) * (2 * Real.pi * I) := by push_cast; ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.exp_pi_mul_I]

end

end WikiPhysics.UniversalCoveringGroup
