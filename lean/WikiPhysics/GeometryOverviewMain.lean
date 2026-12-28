import Mathlib

/-!
# Geometry — גאומטריה

**Experimental axiom:** the curvature parameter of the universe, Ω_K = 0.0007 ± 0.0019 (Planck 2018 results VI with BAO, published bar).
* `flat_within_error_bar`: the Euclidean value 0 lies inside the interval;
* `gauss_triangle`: the spherical excess of the triangle with sides 69, 85, 107 km (rounded sides) is between 14.8 and 15.0 arc seconds.

Theory: `pythagoras_rearranged`, `parallel_sum`, `girard`, `sphere_cavalieri`, `doubling`, `egypt`, `plimpton`, `line_circle`, `cube_defect`, `eratosthenes`,
`circle_on_earth`, `cube_root_two`.
-/

namespace WikiPhysics.GeometryOverviewMain

noncomputable section

axiom OmegaK : ℝ
axiom OmegaK_bar : |OmegaK - 0.0007| ≤ 0.0019

theorem flat_within_error_bar : |(0 : ℝ) - 0.0007| ≤ 0.0019 ∧ |OmegaK - 0| ≤ 0.0026 := by
  have h := abs_le.mp OmegaK_bar
  refine ⟨by rw [abs_le]; constructor <;> norm_num, ?_⟩
  rw [abs_le]; constructor <;> linarith [h.1, h.2]

/-- four triangles and the tilted square fill the big square -/
theorem pythagoras_rearranged (a b c : ℝ) (area : (a + b) ^ 2 = 4 * (1 / 2 * a * b) + c ^ 2) : a ^ 2 + b ^ 2 = c ^ 2 := by linarith

theorem parallel_sum (al be ga al' be' : ℝ) (h1 : al' = al) (h2 : be' = be) (straight : al' + ga + be' = 180) : al + be + ga = 180 := by linarith

/-- three pairs of lunes cover the sphere, the triangle and its antipode three times -/
theorem girard (R a b c S : ℝ) (cover : 4 * R ^ 2 * (a + b + c) = 4 * Real.pi * R ^ 2 + 2 * (2 * S)) : S = R ^ 2 * (a + b + c - Real.pi) := by linarith

theorem octant (R : ℝ) : R ^ 2 * (Real.pi / 2 + Real.pi / 2 + Real.pi / 2 - Real.pi) = 4 * Real.pi * R ^ 2 / 8 := by ring

/-- Heron: (4·area)² for sides 69, 85, 107, and the excess area/R² in arc seconds -/
theorem gauss_triangle (S : ℝ) (hS : 0 < S) (heron : S ^ 2 = 130.5 * (130.5 - 69) * (130.5 - 85) * (130.5 - 107)) :
    2929 < S ∧ S < 2930 ∧ 14.8 < S / 6371 ^ 2 * 206264.8 ∧ S / 6371 ^ 2 * 206264.8 < 15.0 := by
  have h1 : 2929 < S := by by_contra h; push_neg at h; nlinarith
  have h2 : S < 2930 := by by_contra h; push_neg at h; nlinarith
  refine ⟨h1, h2, ?_, ?_⟩ <;> (norm_num; linarith)

/-- volume of the sphere: ∫ π(R² − z²) -/
theorem sphere_cavalieri (R : ℝ) : ∫ z in (-R)..R, Real.pi * (R ^ 2 - z ^ 2) = 4 / 3 * Real.pi * R ^ 3 := by
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub intervalIntegrable_const ((continuous_pow 2).intervalIntegrable _ _),
    intervalIntegral.integral_const, integral_pow]
  simp only [smul_eq_mul]
  push_cast
  ring

/-- the side of the doubled polygon: s' ² = 2 − √(4 − s²) follows from s² = s'²(4 − s'²) -/
theorem doubling (s t : ℝ) (h : s ^ 2 = t ^ 2 * (4 - t ^ 2)) (ht : t ^ 2 ≤ 2) : t ^ 2 = 2 - Real.sqrt (4 - s ^ 2) := by
  have h1 : 4 - s ^ 2 = (2 - t ^ 2) ^ 2 := by rw [h]; ring
  rw [h1, Real.sqrt_sq (by linarith)]; ring

theorem archimedes : (3 + 10 / 71 : ℝ) < Real.pi ∧ Real.pi < 3 + 1 / 7 := by
  constructor
  · have := Real.pi_gt_d4; norm_num at this ⊢; linarith
  · have := Real.pi_lt_d4; norm_num at this ⊢; linarith

/-- 1.26 < log 4/log 3 < 1.27 -/
theorem koch : (3 : ℝ) ^ 126 < 4 ^ 100 ∧ (4 : ℝ) ^ 100 < 3 ^ 127 := by constructor <;> norm_num

theorem sqrt_two : Irrational (Real.sqrt 2) := irrational_sqrt_two

theorem two_reflections (th ph : ℝ) : 2 * th - (-ph) = ph + 2 * th := by ring

theorem egypt : |(16 / 9 : ℝ) ^ 2 - 3.1605| < 0.0001 := by rw [abs_lt]; constructor <;> norm_num

theorem plimpton : 12709 ^ 2 + 13500 ^ 2 = 18541 ^ 2 := by norm_num

theorem line_circle (x : ℝ) : x ^ 2 + (x + 1) ^ 2 = 25 ↔ x = 3 ∨ x = -4 := by
  constructor
  · intro h
    have : (x - 3) * (x + 4) = 0 := by linear_combination h / 2
    rcases mul_eq_zero.mp this with h | h
    · left; linarith
    · right; linarith
  · rintro (rfl | rfl) <;> norm_num

theorem cube_defect : 8 * (360 - 3 * 90) = 720 ∧ 4 * (360 - 3 * 60) = 720 ∧ (8 - 12 + 6 : ℤ) = 2 := by norm_num

theorem eratosthenes : (360 / 7.2 : ℝ) * 5000 = 250000 := by norm_num

theorem circle_on_earth : |2 * 3.14159 * 1000 * (1000 ^ 2 / (6 * 6371 ^ 2)) - (25.8 : ℝ)| < 0.1 := by rw [abs_lt]; constructor <;> norm_num

/-- 2 is not the cube of a rational number (the first step of the impossibility of doubling the cube) -/
theorem cube_root_two : Irrational ((2 : ℝ) ^ (1 / 3 : ℝ)) := by
  have hc : ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  apply irrational_nrt_of_notint_nrt 3 2 (by push_cast; exact hc)
  · rintro ⟨y, hy⟩
    rw [hy] at hc
    have h : y ^ 3 = 2 := by exact_mod_cast hc
    have h1 : 1 < y := by by_contra h'; push_neg at h'; nlinarith [sq_nonneg y, sq_nonneg (y - 1), sq_nonneg (y + 1)]
    have h2 : y < 2 := by by_contra h'; push_neg at h'; nlinarith [sq_nonneg y]
    omega
  · norm_num

end

end WikiPhysics.GeometryOverviewMain
