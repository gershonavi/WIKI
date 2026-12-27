import Mathlib

/-!
# Paraffin wax — פרפין

* `head_on`: the velocities ((1−A)/(1+A))v and (2/(1+A))v conserve momentum and energy.
* `energy_left`: for A = 1, 12, 207 the neutron keeps 0, between 0.71 and 0.72, and more than 0.98 of its energy.
* `chadwick_mass`: from u_p/u_N = (M + 14)/(M + 1): M = (14 − r)/(r − 1); with Chadwick's speeds, M is about 1.16.
* `chadwick_within_error_bar`: with the ratio of recoil speeds as an axiom (7.02 ± 0.70, i.e. the 10 % uncertainty he
  quoted for nitrogen), M lies between 0.9 and 1.5, so a neutron with the mass of a proton is allowed and a massless
  quantum is not (`photon_excluded`).
* `combustion`, `candle`, `hydrogen_density`, `storage`: the remaining numbers.
* `freezing_time`: ρLd²/(2kΔT) for 1 cm of wax is between 68 and 69 minutes; `freezing_ode`: d/dx[ρLx²/2] = ρLx.
* `carbon_dioxide`, `wick`, `chain`, `mean_free_path`: the added worked examples.
-/

namespace WikiPhysics.ParaffinWaxPhysics

noncomputable section

theorem head_on (A v : ℝ) (hA : 0 < A) :
    (1 - A) / (1 + A) * v + A * (2 / (1 + A) * v) = v ∧
      ((1 - A) / (1 + A) * v) ^ 2 + A * (2 / (1 + A) * v) ^ 2 = v ^ 2 := by
  have h : 1 + A ≠ 0 := by positivity
  constructor
  · first | (field_simp; done) | (field_simp; ring)
  · first | (field_simp; done) | (field_simp; ring)

theorem energy_left :
    (((1 : ℝ) - 1) / (1 + 1)) ^ 2 = 0 ∧ (0.71 : ℝ) < ((12 - 1) / (12 + 1)) ^ 2 ∧
      (((12 : ℝ) - 1) / (12 + 1)) ^ 2 < 0.72 ∧ (0.98 : ℝ) < ((207 - 1) / (207 + 1)) ^ 2 := by norm_num

theorem chadwick_mass (M r : ℝ) (hM : 0 < M) (h : r * (M + 1) = M + 14) (hr : r ≠ 1) :
    M = (14 - r) / (r - 1) := by
  have h1 : r - 1 ≠ 0 := sub_ne_zero.mpr hr
  rw [eq_div_iff h1]; linarith

/-- ratio of the maximum recoil speeds of hydrogen and nitrogen -/
axiom recoilRatio : ℝ
axiom recoilRatio_bar : |recoilRatio - 7.02| ≤ 0.70

theorem chadwick_within_error_bar : 0.9 < (14 - recoilRatio) / (recoilRatio - 1) ∧
    (14 - recoilRatio) / (recoilRatio - 1) < 1.5 := by
  have h := abs_le.mp recoilRatio_bar
  have h0 : 0 < recoilRatio - 1 := by linarith [h.1]
  constructor
  · rw [lt_div_iff₀ h0]; linarith [h.1, h.2]
  · rw [div_lt_iff₀ h0]; linarith [h.1, h.2]

/-- a particle with M much smaller than a proton (M ≤ 0.1) would need a ratio above 12 -/
theorem photon_excluded (M : ℝ) (h0 : 0 ≤ M) (h1 : M ≤ 0.1) (h : recoilRatio * (M + 1) = M + 14) : False := by
  have hb := abs_le.mp recoilRatio_bar
  have h2 : recoilRatio ≤ 7.72 := by linarith [hb.2]
  nlinarith

theorem combustion : (2 * 38 : ℕ) = 2 * 25 + 26 ∧ (52 : ℕ) = 2 * 26 ∧ (2 * 25 + 2 : ℕ) = 52 := by norm_num

theorem candle : (58 : ℝ) < 0.005 * 42e6 / 3600 ∧ (0.005 : ℝ) * 42e6 / 3600 < 59 := by norm_num

theorem hydrogen_density :
    (7.9e22 : ℝ) < 0.9 / 352.7 * 6.022e23 * 52 ∧ (0.9 : ℝ) / 352.7 * 6.022e23 * 52 < 8.0e22 := by
  constructor <;> norm_num

theorem storage : (47 : ℝ) < 200 / 4.19 ∧ (200 : ℝ) / 4.19 < 48 := by norm_num

theorem freezing_time : (68 : ℝ) < 900 * 2e5 * 0.01 ^ 2 / (2 * 0.22 * 10) / 60 ∧
    (900 : ℝ) * 2e5 * 0.01 ^ 2 / (2 * 0.22 * 10) / 60 < 69 := by constructor <;> norm_num

theorem freezing_ode (a x : ℝ) : HasDerivAt (fun s => a * s ^ 2 / 2) (a * x) x := by
  have h := ((hasDerivAt_pow 2 x).const_mul a).div_const 2
  convert h using 1
  norm_num; ring

theorem carbon_dioxide : (3.11 : ℝ) < 25 * 44.01 / 352.7 ∧ (25 : ℝ) * 44.01 / 352.7 < 3.13 := by constructor <;> norm_num

theorem wick : (0.37 : ℝ) < 2 * 0.028 / (770 * 9.81 * 20e-6) ∧ (2 : ℝ) * 0.028 / (770 * 9.81 * 20e-6) < 0.38 := by
  constructor <;> norm_num

theorem chain : (3.6 : ℝ) < 29 * 0.127 ∧ (29 : ℝ) * 0.127 < 3.7 := by constructor <;> norm_num

theorem mean_free_path : (0.6 : ℝ) < 1 / (8e22 * 2e-23) ∧ (1 : ℝ) / (8e22 * 2e-23) < 0.63 := by constructor <;> norm_num

end

end WikiPhysics.ParaffinWaxPhysics
