import WikiPhysics.Basic

/-!
# De Sitter universe — יקום דה סיטר

* `exponential_expansion`: a = e^(Ht) solves a' = H a;
* `photon_path`: D(t) = R + (D₀ − R)e^(Ht) solves D' = H D − H R (with c = H R); `beyond_horizon`: if D₀ > R it never reaches 0;
* `friedmann_sinh`: with a³ = (Ωm/ΩΛ)s², c² = s² + 1, the squared rate ΩΛ c²/s² equals Ωm/a³ + ΩΛ;
* `age_within_error_bar`: the age formula with H₀ = 67.4, Ωm = 0.315 lies within the published 13.797 ± 0.023 Gyr
  (**published** bar, Planck 2018; the inputs come from the same data, so this checks the formula, not nature independently);
* `acceleration_start`, `equality_epoch`: brackets for the scale factors 0.613 and 0.772;
* `distance_example`, `arrival_factor`, `bound_radius`: the worked numbers.

**Not checked:** the Friedmann equation itself, the derivative of sinh^(2/3), inflation, and the statements about the far future.
-/

namespace WikiPhysics.DeSitterUniverse

open Real

noncomputable section

theorem exponential_expansion (H t : ℝ) : HasDerivAt (fun s => Real.exp (H * s)) (H * Real.exp (H * t)) t := by
  have l : HasDerivAt (fun s : ℝ => H * s) H t := by simpa using (hasDerivAt_id t).const_mul H
  refine l.exp.congr_deriv ?_
  ring

theorem photon_path (H R D0 t : ℝ) :
    HasDerivAt (fun s => R + (D0 - R) * Real.exp (H * s)) (H * (R + (D0 - R) * Real.exp (H * t)) - H * R) t := by
  refine (((exponential_expansion H t).const_mul (D0 - R)).const_add R).congr_deriv ?_
  ring

theorem beyond_horizon (H R D0 t : ℝ) (hR : 0 < R) (h : R < D0) : 0 < R + (D0 - R) * Real.exp (H * t) := by
  have := mul_pos (sub_pos.mpr h) (Real.exp_pos (H * t))
  linarith

theorem friedmann_sinh (Om OL s c : ℝ) (hm : Om ≠ 0) (hL : OL ≠ 0) (hs : s ≠ 0) (h : c ^ 2 = s ^ 2 + 1) :
    OL * (c ^ 2 / s ^ 2) = Om / (Om / OL * s ^ 2) + OL := by
  rw [h]
  first | (field_simp; ring) | field_simp

/-- Hubble time in Gyr for 67.4 km/s/Mpc. -/
def tH : ℝ := 977.792 / 67.4

def X : ℝ := (√0.685 + 1) / √0.315

def age : ℝ := 2 * tH / (3 * √0.685) * Real.log X

theorem sL : 0.82764 < √(0.685 : ℝ) ∧ √(0.685 : ℝ) < 0.82766 := by
  constructor
  · apply Real.lt_sqrt_of_sq_lt; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem sm : 0.56124 < √(0.315 : ℝ) ∧ √(0.315 : ℝ) < 0.56125 := by
  constructor
  · apply Real.lt_sqrt_of_sq_lt; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem X_bounds : 3.2563 < X ∧ X < 3.2565 := by
  have a := sL
  have b := sm
  have p : 0 < √(0.315 : ℝ) := by linarith [b.1]
  unfold X
  constructor
  · rw [lt_div_iff₀ p]; linarith [a.1, b.2]
  · rw [div_lt_iff₀ p]; linarith [a.2, b.1]

theorem logX : 1.180 < Real.log X ∧ Real.log X < 1.181 := by
  have h := X_bounds
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  have lo : Real.log (3.2563 : ℝ) < Real.log X := Real.log_lt_log (by norm_num) h.1
  have hi : Real.log X < Real.log (3.2565 : ℝ) := Real.log_lt_log (by linarith [h.1]) h.2
  have e (y : ℝ) (hy : 0 < y) : 10 * Real.log y = 17 * Real.log 2 + Real.log (y ^ 10 / 2 ^ 17) := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]; push_cast; ring
  have e1 := e 3.2563 (by norm_num)
  have e2 := e 3.2565 (by norm_num)
  have b1 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 3.2563 ^ 10 / 2 ^ 17 by norm_num)
  have b2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3.2565 ^ 10 / 2 ^ 17 by norm_num)
  have n1 : (0.022 : ℝ) < 1 - (3.2563 ^ 10 / 2 ^ 17)⁻¹ := by norm_num
  have n2 : (3.2565 ^ 10 / 2 ^ 17 : ℝ) - 1 < 0.0235 := by norm_num
  constructor <;> linarith

axiom age_meas : ℝ
axiom age_bar : 13.774 ≤ age_meas ∧ age_meas ≤ 13.820

theorem age_bounds : 13.785 < age ∧ age < 13.802 := by
  have a := sL
  have l := logX
  have p : 0 < 3 * √(0.685 : ℝ) := by linarith [a.1]
  have e : age = (2 * tH * Real.log X) / (3 * √0.685) := by unfold age; ring
  have t1 : (14.5072 : ℝ) < tH := by unfold tH; norm_num
  have t2 : tH < 14.5074 := by unfold tH; norm_num
  have m1 : 14.5072 * 1.180 < tH * Real.log X := by nlinarith [l.1]
  have m2 : tH * Real.log X < 14.5074 * 1.181 := by nlinarith [l.1, l.2]
  rw [e]
  constructor
  · rw [lt_div_iff₀ p]; linarith [a.2]
  · rw [div_lt_iff₀ p]; linarith [a.1]

theorem age_within_error_bar : 13.774 ≤ age ∧ age ≤ 13.820 ∧ |age - age_meas| < 0.046 := by
  have h := age_bounds
  have m := age_bar
  refine ⟨by linarith [h.1], by linarith [h.2], ?_⟩
  rw [abs_lt]; constructor <;> linarith [h.1, h.2, m.1, m.2]

theorem acceleration_start : (0.612 : ℝ) ^ 3 < 0.315 / (2 * 0.685) ∧ (0.315 / (2 * 0.685) : ℝ) < 0.613 ^ 3 := by
  constructor <;> norm_num

theorem equality_epoch : (0.771 : ℝ) ^ 3 < 0.315 / 0.685 ∧ (0.315 / 0.685 : ℝ) < 0.772 ^ 3 := by
  constructor <;> norm_num

theorem distance_example : (0.5 : ℝ) * (1 + 0.5) = 0.75 := by norm_num

theorem arrival_factor : (2.33 : ℝ) < 1 / (1 - 10 / 17.5) ∧ (1 / (1 - 10 / 17.5) : ℝ) < 2.34 ∧ (1 / (1 - 17 / 17.5) : ℝ) = 35 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

theorem bound_radius : (4.9e22 : ℝ) ^ 3 < 3.98e32 / 3.27e-36 ∧ (3.98e32 / 3.27e-36 : ℝ) < 5.0e22 ^ 3 := by
  constructor <;> norm_num

end

end WikiPhysics.DeSitterUniverse
