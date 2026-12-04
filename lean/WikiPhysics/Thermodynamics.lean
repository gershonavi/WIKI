import WikiPhysics.Basic

/-!
# חוקי התרמודינמיקה (Laws of thermodynamics) and
# טמפרטורה תרמודינמית (Thermodynamic temperature)
-/

namespace WikiPhysics.Thermodynamics
open WikiPhysics

/-! ## Second law: heat flowing from hot to cold produces entropy -/

/-- Heat `Q > 0` leaves a reservoir at `Th` and enters one at `Tc < Th`:
the total entropy change `Q/Tc − Q/Th` is positive. -/
theorem entropy_increases (Q Tc Th : ℝ) (hQ : 0 < Q) (hc : 0 < Tc) (hch : Tc < Th) :
    0 < Q / Tc - Q / Th := by
  have : Q / Th < Q / Tc := by gcongr
  linarith

/-- Carnot: if Q_c/Q_h = T_c/T_h then η = 1 − Q_c/Q_h = 1 − T_c/T_h, and 0 < η < 1. -/
theorem carnot_efficiency (Tc Th : ℝ) (hc : 0 < Tc) (hch : Tc < Th) :
    0 < 1 - Tc / Th ∧ 1 - Tc / Th < 1 := by
  have hh : 0 < Th := lt_trans hc hch
  constructor
  · have : Tc / Th < 1 := (div_lt_one hh).2 hch
    linarith
  · have : 0 < Tc / Th := div_pos hc hh
    linarith

/-! ## Third law: a unique ground state has zero entropy -/

theorem boltzmann_unique_ground_state : kB * Real.log 1 = 0 := by simp

/-! ## Scale conversions (thermodynamic temperature) -/

def KtoC (T : ℝ) : ℝ := T - 273.15
def CtoF (t : ℝ) : ℝ := 1.8 * t + 32

theorem k295 : KtoC 295 = 21.85 := by unfold KtoC; norm_num
theorem absolute_zero_F : CtoF (KtoC 0) = -459.67 := by unfold CtoF KtoC; norm_num
theorem ice_rankine : 1.8 * (273.15 : ℝ) = 491.67 := by norm_num

/-! ## Stefan–Boltzmann: 824 K radiates about 60 times as much as 296 K -/

theorem stefan_ratio : 59 < ((824 : ℝ) / 296) ^ 4 ∧ ((824 : ℝ) / 296) ^ 4 < 61 := by
  constructor <;> norm_num

/-! ## Tyre: 300 kPa absolute at 296 K, heated to 316 K at constant volume -/

theorem tyre : 320 < (300 : ℝ) * 316 / 296 ∧ (300 : ℝ) * 316 / 296 < 320.5 := by
  constructor <;> norm_num

/-! ## Latent heats of water (per mole) vs heating by 1 °C (molar heat capacity 75.327 J/(mol K)) -/

theorem melting_about_80 : 79 < (6009.5 : ℝ) / 75.327 ∧ (6009.5 : ℝ) / 75.327 < 81 := by
  constructor <;> norm_num
theorem boiling_about_540 : 535 < (40657 : ℝ) / 75.327 ∧ (40657 : ℝ) / 75.327 < 545 := by
  constructor <;> norm_num
/-- Evaporating 20 mm from a 1.29 m deep pool cools it by about 8.4 °C. -/
theorem pool : 8.3 < (0.02 : ℝ) / 1.29 * 540 ∧ (0.02 : ℝ) / 1.29 * 540 < 8.5 := by
  constructor <;> norm_num

/-! ## Molecular speeds: most probable < mean < root-mean-square

v_p = √(2kT/m), v_mean = √(8kT/(πm)), v_rms = √(3kT/m); the ordering is 2 ≤ 8/π < 3. -/

theorem speed_factors : (2 : ℝ) ≤ 8 / Real.pi ∧ 8 / Real.pi < 3 := by
  have h3 := Real.pi_gt_three
  have h4 := Real.pi_le_four
  have hp := Real.pi_pos
  constructor
  · rw [le_div_iff₀ hp]; linarith
  · rw [div_lt_iff₀ hp]; linarith

/-! ## Air at 296.15 K (M = 28.838 g/mol): 1822 km/h is the r.m.s. speed, not the mean

This backs correction no. 11 in ENWIKI-FIXES.md. -/

/-- v_rms² = 3RT/M in (m/s)²; v_rms ≈ 506.1 m/s ≈ 1822 km/h. -/
theorem air_rms_1822_kmh :
    (1821 / 3.6) ^ 2 < 3 * R * 296.15 / 0.028838 ∧
      3 * R * 296.15 / 0.028838 < (1823 / 3.6) ^ 2 := by
  unfold R kB NA; constructor <;> norm_num

/-- v_mean² = 8RT/(πM) < (1700 km/h)², using π > 3.14. -/
theorem air_mean_below_1700_kmh :
    8 * R * 296.15 / (Real.pi * 0.028838) < (1700 / 3.6) ^ 2 := by
  have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hp := Real.pi_pos
  rw [div_lt_iff₀ (by positivity)]
  have : (1700 / 3.6 : ℝ) ^ 2 * (3.14 * 0.028838) < (1700 / 3.6) ^ 2 * (Real.pi * 0.028838) := by
    gcongr
  have h2 : 8 * R * 296.15 < (1700 / 3.6 : ℝ) ^ 2 * (3.14 * 0.028838) := by
    unfold R kB NA; norm_num
  linarith

/-! ## Close packing: diamond is not close-packed (correction no. 12)

Packing fractions: face-centred cubic π/(3√2) ≈ 0.740, diamond cubic π√3/16 ≈ 0.340. -/

theorem diamond_not_close_packed :
    Real.pi * Real.sqrt 3 / 16 < 0.45 ∧ 0.7 < Real.pi / (3 * Real.sqrt 2) := by
  have h3 := Real.pi_gt_three
  have h4 := Real.pi_le_four
  have s3 : Real.sqrt 3 < 1.75 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have s2 : Real.sqrt 2 < 1.42 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have s2p : 0 < Real.sqrt 2 := by positivity
  have s3p : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  constructor
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith
  · rw [lt_div_iff₀ (by positivity)]; nlinarith

end WikiPhysics.Thermodynamics
