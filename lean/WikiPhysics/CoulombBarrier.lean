import Mathlib

/-!
# Coulomb barrier — מחסום קולון

* `coulomb_constant`: 197.327/137.036 lies between 1.439 and 1.441 MeV·fm.
* `pp_height`: 1.44/2.5 = 0.576 MeV; `thermal_ratio`: 576 keV is 425 to 430 times 1.35 keV.
* `gamow_energy_pp`: 938.272·(π/137.036)² MeV lies between 493 and 493.3 keV.
* `gamow_peak_stationary`: at x with 2 = kT·√E_G·x³ (x = E^(−1/2)) the exponent
  E/kT + √E_G·x has E/kT = √E_G·x/2, so the total is 3E₀/kT.
* `gamow_peak_sun`: 6.07³ < 493.1·1.35²/4 < 6.09³.
* `gamow_peak_DT`: 40³ < 1182·15²/4 < 41³.
* `sin_square_integral`: ∫₀^{π/2} sin² = π/4, the integral behind the factor π b/2.
* `solar_exponent`: 3·6.08/1.35 lies between 13.5 and 13.6.

No experimental axiom: masses, α and the radius constant 1.25 fm are rounded inputs. Rates also contain
nuclear and weak-interaction factors, which are not modelled.
* `finite_size_limit`, `finite_size_pp`: the factor (2/π)(arccos √x − √(x(1−x))) is 1 at x = 0; x = 2.5·6.08/1440 for two protons.
* `gamow_width`: h''(E₀) = 3/(2E₀kT) from √E_G = 2E₀^{3/2}/kT; `width_sun`: Δ² for the Sun. `rate_exponent`: 5/6 − 3/2 + τ/3 = (τ − 2)/3.
* `alpha_uranium`: exit point and reduced mass; `element_118`: barrier 228 MeV and centre-of-mass energy 210 MeV.
* Inputs looked up: S₁₁(0) = 4.09e-25 MeV b (Solar fusion III, 2024), D–T peak 5.0 b at 65 keV, half-life of ²¹²Po 0.299 µs. Exponentials were evaluated numerically, not here.
* `gamow_table`: E_G of D–D, D–³He and p–¹¹B (approximate reduced masses). `screening`: 1.44 MeV fm/22000 fm is 65 eV, 4.8 % of 1.35 keV.
* `muon`: two deuterons at 0.074 nm: 2G between 224 and 226; with the distance divided by 207, between 15.5 and 15.7.
-/

namespace WikiPhysics.CoulombBarrier

noncomputable section

open Real

theorem coulomb_constant : (1.439 : ℝ) < 197.327 / 137.036 ∧ 197.327 / 137.036 < (1.441 : ℝ) := by
  constructor <;> norm_num

theorem pp_height : (1.44 : ℝ) / 2.5 = 0.576 := by norm_num

theorem thermal_ratio : (425 : ℝ) < 576 / 1.35 ∧ 576 / 1.35 < (430 : ℝ) := by
  constructor <;> norm_num

/-- Gamow energy of two protons in keV: 2·(m_p/2)·(πα)² -/
theorem gamow_energy_pp : (493 : ℝ) < 938272 * (π / 137.036) ^ 2 ∧
    938272 * (π / 137.036) ^ 2 < (493.3 : ℝ) := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have h3 : (9.86902 : ℝ) < π ^ 2 := by nlinarith
  have h4 : π ^ 2 < (9.86966 : ℝ) := by nlinarith
  have e : 938272 * (π / 137.036) ^ 2 = π ^ 2 * (938272 / 137.036 ^ 2) := by ring
  rw [e]
  constructor
  · refine lt_trans ?_ (mul_lt_mul_of_pos_right h3 (by norm_num)); norm_num
  · refine lt_trans (mul_lt_mul_of_pos_right h4 (by norm_num)) ?_; norm_num

/-- s = √E_G, x = E^(-1/2), so E = 1/x²; the stationarity condition is 2 = k s x³ -/
theorem gamow_peak_stationary (k s x : ℝ) (hk : 0 < k) (hx : 0 < x) (h : 2 = k * s * x ^ 3) :
    s * x = 2 * (1 / x ^ 2 / k) ∧ 1 / x ^ 2 / k + s * x = 3 * (1 / x ^ 2 / k) := by
  have e : s * x = 2 * (1 / x ^ 2 / k) := by
    rw [div_div, mul_one_div, eq_div_iff (by positivity)]
    linarith [show s * x * (x ^ 2 * k) = k * s * x ^ 3 by ring]
  exact ⟨e, by linarith⟩

theorem gamow_peak_sun : (6.07 : ℝ) ^ 3 < 493.1 * 1.35 ^ 2 / 4 ∧
    493.1 * 1.35 ^ 2 / 4 < (6.09 : ℝ) ^ 3 := by constructor <;> norm_num

theorem gamow_peak_DT : (40 : ℝ) ^ 3 < 1182 * 15 ^ 2 / 4 ∧ 1182 * 15 ^ 2 / 4 < (41 : ℝ) ^ 3 := by
  constructor <;> norm_num

theorem sin_square_integral : ∫ x in (0 : ℝ)..(π / 2), Real.sin x ^ 2 = π / 4 := by
  rw [integral_sin_sq]
  simp
  ring

theorem solar_exponent : (13.5 : ℝ) < 3 * 6.08 / 1.35 ∧ 3 * 6.08 / 1.35 < (13.6 : ℝ) := by
  constructor <;> norm_num

theorem finite_size_limit : 2 / π * (Real.arccos (Real.sqrt 0) - Real.sqrt (0 * (1 - 0))) = 1 := by
  have h := Real.pi_ne_zero
  rw [Real.sqrt_zero, zero_mul, Real.sqrt_zero, Real.arccos_zero, sub_zero]
  field_simp

theorem finite_size_pp : |(2.5 * 6.08 / 1440 : ℝ) - 0.0106| < 0.0001 := by
  rw [abs_lt]; constructor <;> norm_num

/-- y = √E₀, s = √E_G, k = kT; stationarity gives s = 2y³/k -/
theorem gamow_width (k s y : ℝ) (hk : 0 < k) (hy : 0 < y) (h : s = 2 * y ^ 3 / k) :
    3 / 4 * s / y ^ 5 = 3 / (2 * y ^ 2 * k) := by
  have h1 : k ≠ 0 := hk.ne'
  have h2 : y ≠ 0 := hy.ne'
  subst h
  rw [div_eq_div_iff (by positivity) (by positivity)]
  field_simp
  try ring

theorem width_sun : (6.6 : ℝ) ^ 2 < 16 * (6.08 * 1.35 / 3) ∧ 16 * (6.08 * 1.35 / 3) < (6.63 : ℝ) ^ 2 := by
  constructor <;> norm_num

theorem rate_exponent (t : ℝ) : 5 / 6 - 3 / 2 + t / 3 = (t - 2) / 3 := by ring

theorem rate_exponent_values : |((13.5 - 2) / 3 : ℝ) - 3.8| < 0.05 ∧ |((61 - 2) / 3 : ℝ) - 20| < 0.5 := by
  constructor <;> (rw [abs_lt]; constructor <;> norm_num)

theorem alpha_uranium : |(1.44 * 180 / 4.27 : ℝ) - 60.7| < 0.05 ∧
    |(4.0015 * 234.04 / 238.04 * 931.494 : ℝ) - 3665| < 1 := by
  constructor <;> (rw [abs_lt]; constructor <;> norm_num)

theorem element_118 : |(250 * 249 / 297 : ℝ) - 210| < 0.5 ∧ |(1.44 * 1960 / (1.25 * (3.63 + 6.29)) : ℝ) - 228| < 1 := by
  constructor <;> (rw [abs_lt]; constructor <;> norm_num)

theorem gamow_table : |(1876 * 9.86960 / 137.036 ^ 2 : ℝ) - 0.986| < 0.001 ∧ |(2 * 1124.6 * 9.86960 * 4 / 137.036 ^ 2 : ℝ) - 4.73| < 0.01 ∧
    |(2 * 859.6 * 9.86960 * 25 / 137.036 ^ 2 : ℝ) - 22.6| < 0.1 := by
  refine ⟨?_, ?_, ?_⟩ <;> (rw [abs_lt]; constructor <;> norm_num)

theorem screening : |(1.44e6 / 22000 : ℝ) - 65| < 1 ∧ |(65 / 1350 : ℝ) - 0.048| < 0.001 := by
  constructor <;> (rw [abs_lt]; constructor <;> norm_num)

theorem muon : (224 : ℝ) ^ 2 < 986000 / (1.44e6 / 74000) ∧ 986000 / (1.44e6 / 74000) < (226 : ℝ) ^ 2 ∧
    (15.5 : ℝ) ^ 2 < 986000 / (1.44e6 / 74000) / 207 ∧ 986000 / (1.44e6 / 74000) / 207 < (15.7 : ℝ) ^ 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

end

end WikiPhysics.CoulombBarrier
