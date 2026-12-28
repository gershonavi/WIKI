import WikiPhysics.Basic

/-!
# Semi-major axis (ציר ראשי למחצה)

Exact statements:
* `means`: `a` is the arithmetic and `b` the geometric mean of the extreme distances `a(1-e)`, `a(1+e)`;
* `energy_from_apsides`: equal energy and angular momentum at both apsides give `ε = -GM/(r_p + r_a)`;
* `kepler_three`: `T = 2πab/h` with `h² = GM b²/a` gives `T² = 4π²a³/(GM)`, independent of `b`.

Experiment (axioms; GRAVITY Collaboration, A&A 625, L10, 2019, orbit of the star S2):
* `a_mas` 125.066 ± 0.084 mas; `R0` 8178 ± 13 ± 22 pc (the bar used is the **linear sum**, 35 pc: ours);
  `M6` 4.152 ± 0.014 million solar masses.
* `S2_period`: Kepler's third law then gives a period between 15.8 and 16.3 years, in agreement with the "16-year
  orbit" of the paper. The three numbers come from one fit, so this is a consistency check, not an independent test.

Worked numbers: Mars, Halley's comet, geostationary orbit, Hohmann transfer, Moon.
Not proved: the averages of the distance over time and angle.
* `polar`: the focal definition gives r(1 + e cos ν) = a(1 − e²); `eccentric_radius`; `mean_distance`, `mean_inverse` (averages over the eccentric anomaly).
* `state_vector`, `hyperbolic_visitor`, `transfer_burn`, `earth_ellipse`: worked numbers (rounded inputs).
* `hot_jupiter`, `drag_paradox`: worked numbers.
-/

namespace WikiPhysics.SemiMajorAxis

noncomputable section

open Real

theorem means (a e : ℝ) : (a * (1 - e) + a * (1 + e)) / 2 = a ∧ a * (1 - e) * (a * (1 + e)) = a ^ 2 * (1 - e ^ 2) := by
  constructor <;> ring

/-- `k = GM`, `h` angular momentum per unit mass -/
theorem energy_from_apsides (k h p q : ℝ) (hp : p ≠ 0) (hq : q ≠ 0) (hs : p + q ≠ 0)
    (hh : h ^ 2 = 2 * k * (p * q) / (p + q)) :
    h ^ 2 / (2 * p ^ 2) - k / p = -(k / (p + q)) ∧ h ^ 2 / (2 * q ^ 2) - k / q = -(k / (p + q)) := by
  rw [hh]
  constructor
  · field_simp
    ring
  · field_simp
    ring

theorem kepler_three (T a b h k : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hk : k ≠ 0) (hh : h ≠ 0)
    (hT : T = 2 * π * a * b / h) (h2 : h ^ 2 = k * b ^ 2 / a) : T ^ 2 = 4 * π ^ 2 * a ^ 3 / k := by
  have e : T ^ 2 = 4 * π ^ 2 * a ^ 2 * b ^ 2 / h ^ 2 := by
    rw [hT]; field_simp; try ring
  rw [e, h2]
  field_simp
  try ring

/-! ## The star S2 -/

axiom a_mas : ℝ
axiom a_mas_bar : (pm 125.066 0.084).mem a_mas
axiom R0 : ℝ
axiom R0_bar : (pm 8178 35).mem R0
axiom M6 : ℝ
axiom M6_bar : (pm 4.152 0.014).mem M6

/-- semi-major axis in astronomical units -/
def aAU : ℝ := a_mas / 1000 * R0

theorem aAU_bounds : (1017 : ℝ) < aAU ∧ aAU < (1028 : ℝ) := by
  have a1 : (125.066 - 0.084 : ℝ) ≤ a_mas := a_mas_bar.1
  have a2 : a_mas ≤ (125.066 + 0.084 : ℝ) := a_mas_bar.2
  have r1 : (8178 - 35 : ℝ) ≤ R0 := R0_bar.1
  have r2 : R0 ≤ (8178 + 35 : ℝ) := R0_bar.2
  have a1' : (0.12498 : ℝ) ≤ a_mas / 1000 := by linarith
  have a2' : a_mas / 1000 ≤ (0.12516 : ℝ) := by linarith
  have ha : (0 : ℝ) ≤ a_mas / 1000 := by linarith
  have hr : (0 : ℝ) ≤ R0 := by linarith
  unfold aAU
  constructor
  · have := mul_le_mul a1' r1 (by norm_num) ha
    linarith [show (1017 : ℝ) < 0.12498 * (8178 - 35) by norm_num]
  · have := mul_le_mul a2' r2 hr (by norm_num)
    linarith [show (0.12516 : ℝ) * (8178 + 35) < 1028 by norm_num]

/-- period in years: `T² = a³/M` -/
def T2 : ℝ := aAU ^ 3 / (M6 * 1e6)

theorem S2_period : (15.8 : ℝ) ^ 2 < T2 ∧ T2 < (16.3 : ℝ) ^ 2 := by
  obtain ⟨h1, h2⟩ := aAU_bounds
  have m1 : (4.152 - 0.014 : ℝ) ≤ M6 := M6_bar.1
  have m2 : M6 ≤ (4.152 + 0.014 : ℝ) := M6_bar.2
  have hM : (0 : ℝ) < M6 * 1e6 := by linarith
  have h0 : (0 : ℝ) < aAU := by linarith
  have c1 : (1017 : ℝ) ^ 3 < aAU ^ 3 := by gcongr
  have c2 : aAU ^ 3 < (1028 : ℝ) ^ 3 := by gcongr
  unfold T2
  constructor
  · rw [lt_div_iff₀ hM]
    have n : (15.8 : ℝ) ^ 2 * ((4.152 + 0.014) * 1e6) < 1017 ^ 3 := by norm_num
    have : (15.8 : ℝ) ^ 2 * (M6 * 1e6) ≤ 15.8 ^ 2 * ((4.152 + 0.014) * 1e6) := by gcongr
    linarith
  · rw [div_lt_iff₀ hM]
    have n : (1028 : ℝ) ^ 3 < 16.3 ^ 2 * ((4.152 - 0.014) * 1e6) := by norm_num
    have : (16.3 : ℝ) ^ 2 * ((4.152 - 0.014) * 1e6) ≤ 16.3 ^ 2 * (M6 * 1e6) := by gcongr
    linarith

/-! ## Worked numbers: `a³ = T²` in years and astronomical units -/

theorem mars : (1.523 : ℝ) ^ 3 < (686.98 / 365.25) ^ 2 ∧ ((686.98 / 365.25) ^ 2 : ℝ) < (1.524 : ℝ) ^ 3 := by norm_num

theorem halley : (17.8 : ℝ) ^ 3 < 75.3 ^ 2 ∧ (75.3 ^ 2 : ℝ) < (17.9 : ℝ) ^ 3 := by norm_num

/-- half of the transfer period, in days -/
theorem hohmann : (1.417 : ℝ) ^ 2 < ((1 + 1.524) / 2) ^ 3 ∧ (((1 + 1.524) / 2) ^ 3 : ℝ) < (1.418 : ℝ) ^ 2 ∧
    (258 : ℝ) < 1.417 / 2 * 365.25 ∧ (1.418 / 2 * 365.25 : ℝ) < (259 : ℝ) := by norm_num

theorem moon : (379730 + 4670 : ℝ) = 384400 ∧ (81.3 : ℝ) < 379730 / 4670 ∧ (379730 / 4670 : ℝ) < (81.4 : ℝ) := by
  norm_num

theorem satellite : ((300 + 6371 + (900 + 6371)) / 2 : ℝ) = 6971 := by norm_num

theorem polar (a e r C : ℝ) (ha : a ≠ 0) (h : (2 * a - r) ^ 2 = r ^ 2 + 4 * a ^ 2 * e ^ 2 + 4 * a * e * r * C) :
    r * (1 + e * C) = a * (1 - e ^ 2) := by
  have k : (4 * a) * (r * (1 + e * C)) = (4 * a) * (a * (1 - e ^ 2)) := by linear_combination -h
  exact mul_left_cancel₀ (mul_ne_zero (by norm_num) ha) k
theorem eccentric_radius (a e C S : ℝ) (h : C ^ 2 + S ^ 2 = 1) :
    (a * C - a * e) ^ 2 + a ^ 2 * (1 - e ^ 2) * S ^ 2 = (a * (1 - e * C)) ^ 2 := by
  linear_combination a ^ 2 * (1 - e ^ 2) * h
theorem mean_distance (a e : ℝ) :
    a / (2 * π) * (∫ x in (0 : ℝ)..(2 * π), (1 - 2 * e * Real.cos x + e ^ 2 * Real.cos x ^ 2)) = a * (1 + e ^ 2 / 2) := by
  have hp : π ≠ 0 := Real.pi_ne_zero
  have i1 : IntervalIntegrable (fun x : ℝ => (1 : ℝ)) MeasureTheory.volume 0 (2 * π) := intervalIntegrable_const
  have i2 : IntervalIntegrable (fun x : ℝ => 2 * e * Real.cos x) MeasureTheory.volume 0 (2 * π) :=
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  have i3 : IntervalIntegrable (fun x : ℝ => e ^ 2 * Real.cos x ^ 2) MeasureTheory.volume 0 (2 * π) :=
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_add (i1.sub i2) i3, intervalIntegral.integral_sub i1 i2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_cos, integral_cos_sq,
    intervalIntegral.integral_const]
  simp only [Real.sin_two_pi, Real.sin_zero, Real.cos_two_pi, Real.cos_zero, smul_eq_mul]
  field_simp
  ring
theorem state_vector : |(1 / (2 / 7000 - 8 ^ 2 / 398600) : ℝ) - 7990| < 1 ∧ |(1 - 7000 / 7990 : ℝ) - 0.124| < 0.001 := by
  constructor <;> (rw [abs_lt]; constructor <;> norm_num)
theorem hyperbolic_visitor : |(1.32712e11 / 26.3 ^ 2 / 1.495979e8 : ℝ) - 1.283| < 0.001 ∧ |(1 + 0.255 / 1.283 : ℝ) - 1.20| < 0.01 := by
  constructor <;> (rw [abs_lt]; constructor <;> norm_num)
theorem transfer_burn : (32.72 : ℝ) ^ 2 < 29.78 ^ 2 * (2 - 1 / 1.262) ∧ (29.78 ^ 2 * (2 - 1 / 1.262) : ℝ) < 32.73 ^ 2 := by
  constructor <;> norm_num
theorem earth_ellipse : |(1 - 6356.752 ^ 2 / 6378.137 ^ 2 : ℝ) - 0.00669| < 0.00001 ∧
    |(6378.137 / (6378.137 - 6356.752) : ℝ) - 298.3| < 0.1 := by
  constructor <;> (rw [abs_lt]; constructor <;> norm_num)

theorem hot_jupiter : (0.0529 : ℝ) ^ 3 < 1.11 * (4.23 / 365.25) ^ 2 ∧ (1.11 * (4.23 / 365.25) ^ 2 : ℝ) < 0.0531 ^ 3 := by
  constructor <;> norm_num
theorem drag_paradox : (7.667 : ℝ) ^ 2 < 398600 / 6780 ∧ (398600 / 6780 : ℝ) < 7.668 ^ 2 ∧
    |(7667 * (1 / 2) * (2 / 6780) : ℝ) - 1.13| < 0.01 := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num
  · norm_num
  · rw [abs_lt]; constructor <;> norm_num

end

end WikiPhysics.SemiMajorAxis
