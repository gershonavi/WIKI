import WikiPhysics.Basic

/-!
# Law of corresponding states (חוק המצבים המתאימים)

**Experimental axiom:** the critical compressibility factor of argon, `0.290 ± 0.002`, computed from tabulated critical
constants (4.863 MPa, 150.687 K, 535.6 kg/m³). The bar is **ours**.
* `xenon_within_error_bar`: the constants of xenon (5.842 MPa, 289.733 K, 1102.9 kg/m³) give a value inside the bar: the
  law holds for this pair;
* `water_excluded`: water gives about 0.229, outside: the law fails for a polar molecule;
* `van_der_waals_excluded` (3/8) and `dieterici_excluded` (`2/e²`): both simple equations miss the common value.

Derivations: `critical_point` (first and second derivatives vanish), `critical_factor`, `reduced_equation`,
`scaling` (dimensionless form of a pair potential), and a worked reduced pressure.

Not checked: the configuration integral, the coexistence curve, and the figure.
* `lennard_jones_argon`: reduced critical constants 1.312, 0.316, 0.128 (simulation, from memory) give 157 K, 5.4 MPa and Z_c = 0.31. `de_boer_ratio`: Λ* scales as m^(−1/2).
* `boyle`: B = b − a/(RT) vanishes at (27/8) T_c. `vaporisation`: ΔH/(R T_c) of Ar, Kr, Xe lies in 5.1–5.3 and water is above 7.5. `methane_tank`, `guggenheim_argon`: worked numbers (powers as decimal inputs).
-/

namespace WikiPhysics.CorrespondingStates

open WikiPhysics

noncomputable section

axiom zAr : ℝ
axiom zAr_measured : (pm 0.290 0.002).mem zAr

/-- `P M/(R T ρ)` -/
def Zc (P M T r : ℝ) : ℝ := P * M / (8.314462618 * T * r)

theorem xenon_within_error_bar : (pm 0.290 0.002).mem (Zc 5.842e6 0.131293 289.733 1102.9) := by
  constructor
  · show (0.290 : ℝ) - 0.002 ≤ Zc 5.842e6 0.131293 289.733 1102.9
    unfold Zc; norm_num
  · show Zc 5.842e6 0.131293 289.733 1102.9 ≤ (0.290 : ℝ) + 0.002
    unfold Zc; norm_num

theorem argon_value : (0.289 : ℝ) < Zc 4.863e6 0.039948 150.687 535.6 ∧ Zc 4.863e6 0.039948 150.687 535.6 < (0.290 : ℝ) := by
  unfold Zc; constructor <;> norm_num

theorem water_excluded : Zc 22.064e6 0.018015 647.096 322 < zAr := by
  have h : (0.290 : ℝ) - 0.002 ≤ zAr := zAr_measured.1
  have h2 : Zc 22.064e6 0.018015 647.096 322 < (0.24 : ℝ) := by unfold Zc; norm_num
  linarith

theorem van_der_waals_excluded : zAr < 3 / 8 := by
  have h : zAr ≤ (0.290 : ℝ) + 0.002 := zAr_measured.2
  linarith

theorem dieterici_excluded : 2 / Real.exp 1 ^ 2 < zAr := by
  have h : (0.290 : ℝ) - 0.002 ≤ zAr := zAr_measured.1
  have e := Real.exp_one_gt_d9
  have h2 : 2 / Real.exp 1 ^ 2 < (0.28 : ℝ) := by
    have hp : 0 < Real.exp 1 ^ 2 := by positivity
    rw [div_lt_iff₀ hp]
    nlinarith
  linarith

/-- at `V = 3b`, `RT = 8a/(27b)` the slope `−RT/(V−b)² + 2a/V³` and the curvature vanish -/
theorem critical_point (a b : ℝ) (hb : b ≠ 0) :
    -(8 * a / (27 * b)) / (3 * b - b) ^ 2 + 2 * a / (3 * b) ^ 3 = 0 ∧
    2 * (8 * a / (27 * b)) / (3 * b - b) ^ 3 - 6 * a / (3 * b) ^ 4 = 0 ∧
    (8 * a / (27 * b)) / (3 * b - b) - a / (3 * b) ^ 2 = a / (27 * b ^ 2) := by
  have e : 3 * b - b = 2 * b := by ring
  rw [e]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

theorem critical_factor (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    a / (27 * b ^ 2) * (3 * b) / (8 * a / (27 * b)) = 3 / 8 := by
  field_simp

/-- `P = p a/(27b²)`, `V = 3b v`, `RT = 8a t/(27b)` turn the equation into `p = 8t/(3v−1) − 3/v²` -/
theorem reduced_equation (a b p v t : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hv : v ≠ 0) (hv1 : 3 * v - 1 ≠ 0)
    (h : p * (a / (27 * b ^ 2)) = 8 * a * t / (27 * b) / (b * (3 * v - 1)) - a / (3 * b * v) ^ 2) :
    p = 8 * t / (3 * v - 1) - 3 / v ^ 2 := by
  have e : 8 * a * t / (27 * b) / (b * (3 * v - 1)) - a / (3 * b * v) ^ 2
      = (8 * t / (3 * v - 1) - 3 / v ^ 2) * (a / (27 * b ^ 2)) := by
    field_simp
    ring
  rw [e] at h
  have hk : a / (27 * b ^ 2) ≠ 0 := div_ne_zero ha (mul_ne_zero (by norm_num) (pow_ne_zero 2 hb))
  exact mul_right_cancel₀ hk h

/-- a pair potential `ε φ(r/σ)` in thermal units depends only on `T* = kT/ε` and `r/σ` -/
theorem scaling (ε kT φ : ℝ) (he : ε ≠ 0) (hk : kT ≠ 0) : ε * φ / kT = φ / (kT / ε) := by
  field_simp

theorem reduced_example : (8 : ℝ) * 1.2 / (3 * 2 - 1) - 3 / 2 ^ 2 = 1.17 := by norm_num

theorem boiling_ratios : (0.57 : ℝ) < 87.30 / 150.687 ∧ 87.30 / 150.687 < (0.58 : ℝ) ∧
    (0.56 : ℝ) < 165.05 / 289.733 ∧ 165.05 / 289.733 < (0.58 : ℝ) ∧ (0.81 : ℝ) < 4.22 / 5.195 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem lennard_jones_argon : |(1.312 * 119.8 : ℝ) - 157| < 0.5 ∧
    |(0.128 * 119.8 * 1.380649e-23 / (3.405e-10) ^ 3 / 1e6 : ℝ) - 5.4| < 0.05 ∧ |(0.128 / (0.316 * 1.312) : ℝ) - 0.31| < 0.005 := by
  refine ⟨?_, ?_, ?_⟩ <;> (rw [abs_lt]; constructor <;> norm_num)

theorem de_boer_ratio (x3 : ℝ) (h0 : 0 < x3) (h : x3 ^ 2 = 2.677 ^ 2 * (4.0026 / 3.016)) : |x3 - 3.08| < 0.01 := by
  rw [abs_lt]; constructor <;> nlinarith

theorem boyle (a b Rg : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hR : Rg ≠ 0) :
    b - a / (Rg * (27 / 8 * (8 * a / (27 * b * Rg)))) = 0 := by
  have e : Rg * (27 / 8 * (8 * a / (27 * b * Rg))) = a / b := by
    first | (field_simp; done) | (field_simp; ring)
  rw [e, div_div_cancel₀ ha, sub_self]

theorem vaporisation : (5.1 : ℝ) < 6430 / (8.314 * 150.7) ∧ 6430 / (8.314 * 150.7) < (5.3 : ℝ) ∧
    (5.1 : ℝ) < 9080 / (8.314 * 209.5) ∧ 9080 / (8.314 * 209.5) < (5.3 : ℝ) ∧
    (5.1 : ℝ) < 12640 / (8.314 * 289.7) ∧ 12640 / (8.314 * 289.7) < (5.3 : ℝ) ∧ (7.5 : ℝ) < 40650 / (8.314 * 647.1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

theorem methane_tank : |(10e6 * 0.01604 / (8.314 * 300) : ℝ) - 64.3| < 0.1 ∧ |(64.3 / 0.8325 : ℝ) - 77| < 0.5 := by
  constructor <;> (rw [abs_lt]; constructor <;> norm_num)

theorem guggenheim_argon : |((1 + 3 / 4 * 0.421 + 7 / 4 * 0.7494) * 535.6 : ℝ) - 1407| < 2 := by rw [abs_lt]; constructor <;> norm_num

end

end WikiPhysics.CorrespondingStates
