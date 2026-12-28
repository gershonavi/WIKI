import WikiPhysics.Basic

/-!
# Scalar potential — פוטנציאל סקלרי

* No experimental axiom: the article is a mathematical one. GM of the Earth and its radius enter as plain numbers.
* `Fx_eq`, `Fy_eq`: the first example, F = −∇V for V = x²y + 3x − 2y² (partial derivatives).
  `work_path1`, `work_path2`: the work along the two paths is 3, equal to V(0,0) − V(1,2) (`work_potential`).
* `hole_dy`, `hole_dx`: for F = (−y, x)/(x²+y²) both cross derivatives equal (y²−x²)/(x²+y²)², so the curl is zero.
* `gravity`: the derivative of −GM/r is GM/r².
* `ball_inside`, `ball_match`: the potential inside a uniform ball and its matching on the surface.
* `exact_height`, `iss`, `escape`: height formula, the 400 km example, the escape speed squared.
* Not proved: the general equivalence theorem (Stokes, path independence), the integral formula over sources.
-/

namespace WikiPhysics.ScalarPotentialArticle

noncomputable section

def V (x y : ℝ) : ℝ := x ^ 2 * y + 3 * x - 2 * y ^ 2

theorem Fx_eq (x y : ℝ) : HasDerivAt (fun s => V s y) (2 * x * y + 3) x := by
  have h1 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
  have h2 : HasDerivAt (fun s : ℝ => 3 * s) 3 x := by simpa using (hasDerivAt_id x).const_mul 3
  exact ((h1.mul_const y).add h2).sub_const (2 * y ^ 2)

theorem Fy_eq (x y : ℝ) : HasDerivAt (fun s => V x s) (x ^ 2 - 4 * y) y := by
  have h1 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * y) y := by simpa using hasDerivAt_pow 2 y
  have h2 : HasDerivAt (fun s : ℝ => x ^ 2 * s) (x ^ 2) y := by
    simpa using (hasDerivAt_id y).const_mul (x ^ 2)
  have h := (h2.add_const (3 * x)).sub (h1.const_mul 2)
  have e : x ^ 2 - 4 * y = x ^ 2 - 2 * (2 * y) := by ring
  rw [e]
  exact h

theorem work_potential : V 0 0 - V 1 2 = 3 := by unfold V; norm_num

theorem work_path1 : (∫ _ in (0 : ℝ)..1, (-3 : ℝ)) + (∫ y in (0 : ℝ)..2, (-1 + 4 * y)) = 3 := by
  have h : (∫ y in (0 : ℝ)..2, (-1 + 4 * y)) = 6 := by
    rw [intervalIntegral.integral_add (by simp) (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_const_mul, integral_id]
    simp; norm_num
  rw [h]; simp; norm_num

theorem work_path2 : (∫ y in (0 : ℝ)..2, 4 * y) + (∫ x in (0 : ℝ)..1, (-3 + -4 * x)) = 3 := by
  have h : (∫ x in (0 : ℝ)..1, (-3 + -4 * x)) = -5 := by
    rw [intervalIntegral.integral_add (by simp) (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_const_mul, integral_id]
    simp; norm_num
  rw [h, intervalIntegral.integral_const_mul, integral_id]; norm_num

theorem hole_dy (x y : ℝ) (h : x ^ 2 + y ^ 2 ≠ 0) :
    HasDerivAt (fun s => s / (s ^ 2 + y ^ 2)) ((y ^ 2 - x ^ 2) / (x ^ 2 + y ^ 2) ^ 2) x := by
  have h1 : HasDerivAt (fun s : ℝ => s ^ 2 + y ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).add_const (y ^ 2)
  have h2 := (hasDerivAt_id x).div h1 h
  have e : (y ^ 2 - x ^ 2) / (x ^ 2 + y ^ 2) ^ 2 =
      (1 * (x ^ 2 + y ^ 2) - id x * (2 * x)) / (x ^ 2 + y ^ 2) ^ 2 := by
    simp only [id]; congr 1; ring
  rw [e]; exact h2

theorem hole_dx (x y : ℝ) (h : x ^ 2 + y ^ 2 ≠ 0) :
    HasDerivAt (fun s => -s / (x ^ 2 + s ^ 2)) ((y ^ 2 - x ^ 2) / (x ^ 2 + y ^ 2) ^ 2) y := by
  have h1 : HasDerivAt (fun s : ℝ => x ^ 2 + s ^ 2) (2 * y) y := by
    simpa using (hasDerivAt_pow 2 y).const_add (x ^ 2)
  have h2 := (hasDerivAt_id y).neg.div h1 h
  have e : (y ^ 2 - x ^ 2) / (x ^ 2 + y ^ 2) ^ 2 =
      (-1 * (x ^ 2 + y ^ 2) - -y * (2 * y)) / (x ^ 2 + y ^ 2) ^ 2 := by
    congr 1; ring
  rw [e]; exact h2

theorem gravity (GM r : ℝ) (hr : r ≠ 0) : HasDerivAt (fun s => -GM * s⁻¹) (GM / r ^ 2) r := by
  have h := (hasDerivAt_inv hr).const_mul (-GM)
  have e : GM / r ^ 2 = -GM * -(r ^ 2)⁻¹ := by rw [div_eq_mul_inv]; ring
  rw [e]; exact h

theorem ball_inside (GM R r : ℝ) :
    HasDerivAt (fun s => -(GM / (2 * R ^ 3)) * (3 * R ^ 2 - s ^ 2)) (GM / (2 * R ^ 3) * (2 * r)) r := by
  have h1 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
  have h := (h1.const_sub (3 * R ^ 2)).const_mul (-(GM / (2 * R ^ 3)))
  have e : GM / (2 * R ^ 3) * (2 * r) = -(GM / (2 * R ^ 3)) * -(2 * r) := by ring
  rw [e]; exact h

theorem ball_match (GM R : ℝ) (hR : R ≠ 0) :
    -(GM / (2 * R ^ 3)) * (3 * R ^ 2 - R ^ 2) = -(GM / R) := by
  first | (field_simp; ring) | field_simp

theorem exact_height (GM R h : ℝ) (hR : R ≠ 0) (hh : R + h ≠ 0) :
    -(GM / (R + h)) + GM / R = GM / R * (h / (R + h)) := by
  first | (field_simp; ring) | field_simp

theorem iss : (3.69e6 : ℝ) < 3.986e14 / 6.371e6 * (4e5 / (6.371e6 + 4e5)) ∧
    3.986e14 / 6.371e6 * (4e5 / (6.371e6 + 4e5)) < (3.7e6 : ℝ) := by
  constructor <;> norm_num

theorem escape : (11180 : ℝ) ^ 2 < 2 * (3.986e14 / 6.371e6) ∧
    2 * (3.986e14 / 6.371e6) < (11190 : ℝ) ^ 2 := by
  constructor <;> norm_num

end

end WikiPhysics.ScalarPotentialArticle
