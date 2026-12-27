import Mathlib

/-!
# Ion implantation — השתלת יונים

* `orbit_radius_sq`: r = mv/(qB) and ½mv² = qV give r² = 2mV/(qB²).
* `boron_radius`: for ¹¹B at 80 kV and 0.5 T, r² lies between 0.270² and 0.271² m².
* `dose_time`: 1e15 per cm² on a 300 mm wafer at 10 mA takes 11.3 to 11.4 s.
* `threshold_shift`: 1e12 per cm² under a 10 nm oxide shifts the threshold by 0.46 to 0.47 V.
* `max_transfer`: the head-on energy transfer 4M₁M₂/(M₁+M₂)²; it is at most 1.
* `gaussian_peak`: the peak concentration lies between 5.69e18 and 5.71e18 per cm³.
* `displacements`: 0.8·70000/30 lies between 1866 and 1867.
* `simox_dose`: 4.4e17 per cm².
* `anneal_long`, `anneal_short`: the widened variance for 30 min and for 10 s.

No experimental axiom: ranges, straggles and the diffusivity are rounded table values, used as inputs.
The Gaussian profile is a first approximation; channelling and skewness are not modelled.
-/

namespace WikiPhysics.IonImplantation

noncomputable section

open Real

theorem orbit_radius_sq (m v q B V r : ℝ) (hq : q ≠ 0) (hB : B ≠ 0)
    (h1 : 1 / 2 * m * v ^ 2 = q * V) (h2 : r = m * v / (q * B)) :
    r ^ 2 = 2 * m * V / (q * B ^ 2) := by
  have e : m ^ 2 * v ^ 2 = 2 * m * (q * V) := by rw [← h1]; ring
  rw [h2, div_pow, mul_pow, e, div_eq_div_iff (by positivity) (by positivity)]
  ring

theorem boron_radius :
    (0.270 : ℝ) ^ 2 < 2 * (11.009 * 1.66054e-27) * 80000 / (1.602177e-19 * 0.5 ^ 2) ∧
    2 * (11.009 * 1.66054e-27) * 80000 / (1.602177e-19 * 0.5 ^ 2) < (0.271 : ℝ) ^ 2 := by
  constructor <;> norm_num

theorem dose_time :
    (11.3 : ℝ) < 1e15 * (π * 15 ^ 2) * 1.602177e-19 / 0.010 ∧
    1e15 * (π * 15 ^ 2) * 1.602177e-19 / 0.010 < (11.4 : ℝ) := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith

theorem threshold_shift :
    (0.46 : ℝ) < 1.602177e-19 * 1e12 / (3.9 * 8.854e-14 / 1e-6) ∧
    1.602177e-19 * 1e12 / (3.9 * 8.854e-14 / 1e-6) < (0.47 : ℝ) := by
  constructor <;> norm_num

/-- struck atom leaves with speed 2 M₁ v/(M₁+M₂) -/
theorem max_transfer (M1 M2 v : ℝ) (h1 : 0 < M1) (h2 : 0 < M2) (hv : v ≠ 0) :
    (1 / 2 * M2 * (2 * M1 * v / (M1 + M2)) ^ 2) / (1 / 2 * M1 * v ^ 2)
      = 4 * M1 * M2 / (M1 + M2) ^ 2 := by
  have h3 : M1 + M2 ≠ 0 := by positivity
  have h4 : M1 ≠ 0 := h1.ne'
  first | (field_simp; ring) | field_simp

theorem transfer_at_most_one (M1 M2 : ℝ) (h1 : 0 < M1) (h2 : 0 < M2) :
    4 * M1 * M2 / (M1 + M2) ^ 2 ≤ 1 := by
  rw [div_le_one (by positivity)]
  nlinarith [sq_nonneg (M1 - M2)]

theorem boron_transfer : (0.80 : ℝ) < 4 * 11 * 28 / (11 + 28) ^ 2 ∧
    4 * 11 * 28 / (11 + 28) ^ 2 < (0.82 : ℝ) := by constructor <;> norm_num

/-- √(2π) lies between 2.5066 and 2.5067 -/
theorem sqrt_two_pi : (2.5066 : ℝ) < √(2 * π) ∧ √(2 * π) < (2.5067 : ℝ) := by
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num; linarith
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num; linarith

theorem gaussian_peak : (5.69e18 : ℝ) < 1e14 / (√(2 * π) * 7e-6) ∧
    1e14 / (√(2 * π) * 7e-6) < (5.71e18 : ℝ) := by
  obtain ⟨a, b⟩ := sqrt_two_pi
  have p : 0 < √(2 * π) * 7e-6 := by positivity
  constructor
  · rw [lt_div_iff₀ p]; linarith
  · rw [div_lt_iff₀ p]; linarith

theorem displacements : (1866 : ℝ) < 0.8 * 70000 / (2 * 15) ∧
    0.8 * 70000 / (2 * 15) < (1867 : ℝ) := by constructor <;> norm_num

theorem simox_dose : (2 : ℝ) * 2.2e22 * 1e-5 = 4.4e17 := by norm_num

/-- variances in cm²: 30 minutes at D = 1.4e-14 cm²/s widens 70 nm to between 99 and 100 nm -/
theorem anneal_long : (9.9e-6 : ℝ) ^ 2 < (7e-6) ^ 2 + 2 * 1.4e-14 * 1800 ∧
    (7e-6 : ℝ) ^ 2 + 2 * 1.4e-14 * 1800 < (1.0e-5) ^ 2 := by constructor <;> norm_num

/-- ten seconds widens it by less than 0.3 nm -/
theorem anneal_short : (7e-6 : ℝ) ^ 2 + 2 * 1.4e-14 * 10 < (7.03e-6) ^ 2 := by norm_num

end

end WikiPhysics.IonImplantation
