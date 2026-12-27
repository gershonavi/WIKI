import Mathlib

/-!
# Killing vector — וקטור קילינג

* `plane_rotation_isometry_defect`: carrying two points by ε·(−y, x) changes the squared distance by
  exactly ε² times itself, so there is no first-order change.
* `plane_shear_defect`: for the shear (y, 0) the change is 2ε·Δx·Δy + ε²Δy², first order in ε.
* `sphere_Ry_phiphi`, `sphere_Ry_thetaphi`: components of the Killing equation for a tilted rotation.
* `count`: n + n(n−1)/2 = n(n+1)/2, and 3, 10 for n = 2, 4.
* `geodesic_conservation`: a symmetric u⊗u contracted with an antisymmetric matrix vanishes.
* `infall_speed`: E = 1 and L = 0 give (dr/dτ)² = 2M/r.
* `redshift_3M`: 0.577² < 1/3 < 0.578².
* `surface_gravity`: M/(2M)² = 1/(4M).
* `gravitational_redshift_within_error_bar`: the predicted ratio 1 lies in the measured interval.

Experimental axiom: Pound & Snider 1965, ratio measured/predicted = 0.9990 ± 0.0076 (published bar,
quoted from memory). Not proved here: the general theory on manifolds; only component calculations.
-/

namespace WikiPhysics.KillingVector

noncomputable section

/-- squared distance of two points of the plane displaced by e·(−y, x), written with differences -/
theorem plane_rotation_isometry_defect (e dx dy : ℝ) :
    (dx - e * dy) ^ 2 + (dy + e * dx) ^ 2 = (1 + e ^ 2) * (dx ^ 2 + dy ^ 2) := by ring

theorem plane_shear_defect (e dx dy : ℝ) :
    (dx + e * dy) ^ 2 + dy ^ 2 - (dx ^ 2 + dy ^ 2) = 2 * e * dx * dy + e ^ 2 * dy ^ 2 := by ring

theorem plane_shear_example : ((1 : ℝ) + 0.01 * 1) ^ 2 + 1 ^ 2 = 2.0201 := by norm_num

/-- φφ component of the Lie derivative of the sphere metric along R_y -/
theorem sphere_Ry_phiphi (t p : ℝ) (h : Real.sin t ≠ 0) :
    Real.cos p * (2 * Real.sin t * Real.cos t)
      + 2 * Real.sin t ^ 2 * (-(Real.cos t / Real.sin t) * Real.cos p) = 0 := by
  have e : Real.sin t ^ 2 * (Real.cos t / Real.sin t) = Real.sin t * Real.cos t := by
    first | (field_simp; ring) | field_simp
  linear_combination (-2 * Real.cos p) * e

/-- θφ component: d/dθ of −cot θ is 1/sin²θ -/
theorem sphere_Ry_thetaphi (t p : ℝ) (h : Real.sin t ≠ 0) :
    -Real.sin p + Real.sin t ^ 2 * (1 / Real.sin t ^ 2 * Real.sin p) = 0 := by
  have e : Real.sin t ^ 2 * (1 / Real.sin t ^ 2) = 1 := by
    rw [mul_one_div, div_self (pow_ne_zero 2 h)]
  linear_combination Real.sin p * e

theorem count (n : ℝ) : n + n * (n - 1) / 2 = n * (n + 1) / 2 := by ring

theorem count_examples : (2 * (2 + 1) / 2 = 3) ∧ (4 * (4 + 1) / 2 = 10) := by
  constructor <;> norm_num

/-- u^μ u^ν A_{μν} = 0 when A is antisymmetric -/
theorem geodesic_conservation {n : ℕ} (u : Fin n → ℝ) (A : Fin n → Fin n → ℝ)
    (hA : ∀ i j, A i j = -A j i) : ∑ i, ∑ j, u i * u j * A i j = 0 := by
  have h : ∑ i, ∑ j, u i * u j * A i j = -∑ i, ∑ j, u i * u j * A i j := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hA j i]
    ring
  linarith

/-- −E²/f + v²/f = −1 with E = 1 and f = 1 − 2M/r -/
theorem infall_speed (M r v : ℝ) (hf : 1 - 2 * M / r ≠ 0)
    (h : -(1 : ℝ) ^ 2 / (1 - 2 * M / r) + v ^ 2 / (1 - 2 * M / r) = -1) :
    v ^ 2 = 2 * M / r := by
  have e : (-(1 : ℝ) ^ 2 + v ^ 2) / (1 - 2 * M / r) = -1 := by rw [add_div]; exact h
  rw [div_eq_iff hf] at e
  linarith

theorem infall_8M (M : ℝ) (hM : M ≠ 0) : 2 * M / (8 * M) = (0.5 : ℝ) ^ 2 := by
  rw [mul_div_mul_right _ _ hM]; norm_num

theorem redshift_3M : (0.577 : ℝ) ^ 2 < 1 / 3 ∧ (1 : ℝ) / 3 < 0.578 ^ 2 := by
  constructor <;> norm_num

theorem surface_gravity (M : ℝ) (hM : M ≠ 0) : M / (2 * M) ^ 2 = 1 / (4 * M) := by
  rw [div_eq_div_iff (by positivity) (by positivity)]; ring

theorem tower_shift : (2.45e-15 : ℝ) < 9.80 * 22.5 / 299792458 ^ 2 ∧
    9.80 * 22.5 / 299792458 ^ 2 < (2.46e-15 : ℝ) := by constructor <;> norm_num

/-- measured shift divided by g h/c² -/
axiom ratio : ℝ
/-- Pound & Snider 1965: 0.9990 ± 0.0076 -/
axiom ratio_bar : |ratio - 0.9990| ≤ 0.0076

theorem gravitational_redshift_within_error_bar : |(1 : ℝ) - 0.9990| ≤ 0.0076 := by
  rw [abs_le]; constructor <;> norm_num

theorem no_shift_excluded : ratio ≠ 0 := by
  intro h
  have b := (abs_le.mp ratio_bar).1
  rw [h] at b; norm_num at b

end

end WikiPhysics.KillingVector
