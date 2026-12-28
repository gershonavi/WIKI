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

end

end WikiPhysics.CoulombBarrier
