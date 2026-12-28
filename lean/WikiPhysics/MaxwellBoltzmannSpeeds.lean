import Mathlib

/-!
# Maxwell–Boltzmann distribution — התפלגות מקסוול-בולצמן

* `peak`: d/dv [v² e^(−av²)] = (2v − 2av³) e^(−av²); `peak_zero`: it vanishes when a v² = 1.
* `mean_ratio`, `rms_ratio`: (8/π)/2 = 4/π and 3/2 are the squared ratios to the most probable speed.
* `nitrogen_peak`, `nitrogen_rms`: 2kT/m and 3kT/m for N₂ at 300 K give 422 and 517 m/s.
* `tail`: if E' = −(2/√π) e^(−x²) (the derivative of erfc) then E + (2x/√π) e^(−x²) has derivative −(4/√π) x² e^(−x²).
* `sound_within_error_bar`: γkT/m for the mean molecule of air at 300 K agrees with the measured speed of sound
  (axiom: 347 ± 2 m/s, OUR bar) within 4 m/s.
* `free_path`, `evaporation`, `doppler`: the remaining worked numbers.
-/

namespace WikiPhysics.MaxwellBoltzmannSpeeds

noncomputable section

theorem gauss_deriv (a v : ℝ) :
    HasDerivAt (fun s => Real.exp (-(a * s ^ 2))) (Real.exp (-(a * v ^ 2)) * (-(2 * a * v))) v := by
  have h1 : HasDerivAt (fun s : ℝ => -(a * s ^ 2)) (-(2 * a * v)) v := by
    have h := ((hasDerivAt_pow 2 v).const_mul a).neg
    convert h using 1
    norm_num; ring
  exact h1.exp

theorem peak (a v : ℝ) :
    HasDerivAt (fun s => s ^ 2 * Real.exp (-(a * s ^ 2))) ((2 * v - 2 * a * v ^ 3) * Real.exp (-(a * v ^ 2))) v := by
  have h2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * v) v := by simpa using hasDerivAt_pow 2 v
  have h := h2.mul (gauss_deriv a v)
  convert h using 1
  ring

theorem peak_zero (a v : ℝ) (h : a * v ^ 2 = 1) : 2 * v - 2 * a * v ^ 3 = 0 := by linear_combination (-2 * v) * h

theorem mean_ratio (x : ℝ) (hx : x ≠ 0) : (8 * x / Real.pi) / (2 * x) = 4 / Real.pi := by
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [div_div, div_eq_div_iff (mul_ne_zero hp (mul_ne_zero two_ne_zero hx)) hp]
  ring

theorem rms_ratio (x : ℝ) (hx : x ≠ 0) : (3 * x) / (2 * x) = 3 / 2 := mul_div_mul_right 3 2 hx

theorem nitrogen_peak : (421 : ℝ) ^ 2 < 2 * 1.380649e-23 * 300 / (28.0134 * 1.66053907e-27) ∧
    (2 : ℝ) * 1.380649e-23 * 300 / (28.0134 * 1.66053907e-27) < 423 ^ 2 := by constructor <;> norm_num

theorem nitrogen_rms : (516 : ℝ) ^ 2 < 3 * 1.380649e-23 * 300 / (28.0134 * 1.66053907e-27) ∧
    (3 : ℝ) * 1.380649e-23 * 300 / (28.0134 * 1.66053907e-27) < 518 ^ 2 := by constructor <;> norm_num

theorem tail (E : ℝ → ℝ) (c x : ℝ) (hE : HasDerivAt E (-(2 * c) * Real.exp (-(1 * x ^ 2))) x) :
    HasDerivAt (fun s => E s + 2 * c * s * Real.exp (-(1 * s ^ 2))) (-(4 * c * x ^ 2) * Real.exp (-(1 * x ^ 2))) x := by
  have h1 : HasDerivAt (fun s : ℝ => 2 * c * s) (2 * c) x := by simpa using (hasDerivAt_id x).const_mul (2 * c)
  have h := hE.add (h1.mul (gauss_deriv 1 x))
  convert h using 1
  ring

/-- measured speed of sound in dry air at 300 K, m/s -/
axiom soundSpeed : ℝ
axiom soundSpeed_bar : |soundSpeed - 347| ≤ 2

theorem sound_within_error_bar :
    |Real.sqrt (1.4 * 1.380649e-23 * 300 / (28.965 * 1.66053907e-27)) - soundSpeed| ≤ 4 := by
  have h := abs_le.mp soundSpeed_bar
  have h1 : (346 : ℝ) < Real.sqrt (1.4 * 1.380649e-23 * 300 / (28.965 * 1.66053907e-27)) :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  have h2 : Real.sqrt (1.4 * 1.380649e-23 * 300 / (28.965 * 1.66053907e-27)) < (348 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  rw [abs_le]; constructor <;> linarith [h.1, h.2]

theorem free_path : (1.48e7 : ℝ) ^ 2 < 2 * (Real.pi * 0.37e-9 ^ 2 * 2.446e25) ^ 2 ∧
    2 * (Real.pi * 0.37e-9 ^ 2 * 2.446e25) ^ 2 < (1.50e7 : ℝ) ^ 2 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have e : (0.37e-9 : ℝ) ^ 2 * 2.446e25 = 3348574 := by norm_num
  have e2 : Real.pi * (0.37e-9 : ℝ) ^ 2 * 2.446e25 = Real.pi * 3348574 := by rw [mul_assoc, e]
  rw [e2]
  constructor <;> nlinarith

theorem evaporation : (0.884 : ℝ) < (1 - 0.156) / (1 - 0.046) ∧ ((1 : ℝ) - 0.156) / (1 - 0.046) < 0.885 := by
  constructor <;> norm_num

theorem doppler : (1000 : ℝ) ^ 2 < 8 * 1.380649e-23 * 500 * Real.log 2 / (22.99 * 1.66053907e-27) ∧
    8 * 1.380649e-23 * 500 * Real.log 2 / (22.99 * 1.66053907e-27) < (1002 : ℝ) ^ 2 := by
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith

end

end WikiPhysics.MaxwellBoltzmannSpeeds
