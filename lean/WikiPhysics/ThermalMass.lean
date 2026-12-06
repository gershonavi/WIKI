import WikiPhysics.Basic

/-!
# Thermal mass — where heat capacity comes from, and the building worked numbers

* Experimental axiom: isobaric specific heat of dry air at 300 K, 0.1 MPa, from the reference
  equation of state fitted to measured heat capacities (Lemmon et al., J. Phys. Chem. Ref. Data 29, 331
  (2000)): c_p = 1006 J/(kg K), estimated uncertainty 1 %.
* Theory: rigid diatomic molecules (3 translations + 2 rotations, vibrations frozen):
  c_p = (5/2 + 1) R / M = 7R/2M = 1004.7 J/(kg K) — inside the bar.
* Excluded: no rotation (5R/2M = 717.6) and classical vibration too (9R/2M = 1291.7).
* Worked numbers: copper gear, volumetric heat capacity of concrete vs air, lumped RC response,
  penetration depth of the daily wave in concrete, wall time lag, contact temperature (effusivity),
  steady state independent of C.
-/

namespace WikiPhysics.ThermalMass

/-- Lemmon et al. 2000: c_p(air, 300 K, 0.1 MPa) = 1006 J/(kg K) ± 1 %. -/
axiom cp_air : ℝ
axiom cp_air_measured : (pm 1006 10).mem cp_air

theorem rigid_diatomic_within_error_bar : (pm 1006 10).mem (7 / 2 * R / 0.0289647) := by
  unfold R kB NA; constructor <;> norm_num

theorem no_rotation_excluded : ¬ (pm 1006 10).mem (5 / 2 * R / 0.0289647) := by
  unfold R kB NA; rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem classical_vibration_excluded : ¬ (pm 1006 10).mem (9 / 2 * R / 0.0289647) := by
  unfold R kB NA; rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem copper_gear : (6.50 : ℝ) < 250 / 38.46 ∧ (250 : ℝ) / 38.46 < 6.501 ∧ (38.46 : ℝ) / 0.3846 = 100 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

theorem concrete_vs_air : (1600 : ℝ) < 2300 * 880 / (1.2 * 1006) := by norm_num

/-- Steady state of C dT/dt = UA (T_out − T) + Q: T = T_out + Q/UA, whatever C is. -/
theorem steady_state (C UA Tout Q T : ℝ) (hU : UA ≠ 0) (h : C * 0 = UA * (Tout - T) + Q) :
    T = Tout + Q / UA := by
  field_simp; linarith

theorem omega_tau_light : 7.2722 < 2 * Real.pi * 1e5 / 86400 ∧ 2 * Real.pi * 1e5 / 86400 < 7.2723 := by
  have h1 := Real.pi_gt_d6; have h2 := Real.pi_lt_d6
  constructor <;> nlinarith

theorem light_house_swing (x : ℝ) (h1 : 7.2722 < x) (h2 : x < 7.2723) :
    1.088 < 8 / Real.sqrt (1 + x ^ 2) ∧ 8 / Real.sqrt (1 + x ^ 2) < 1.09 := by
  have hs1 : 7.34 < Real.sqrt (1 + x ^ 2) := (Real.lt_sqrt (by norm_num)).mpr (by nlinarith)
  have hs2 : Real.sqrt (1 + x ^ 2) < 7.35 := (Real.sqrt_lt' (by norm_num)).mpr (by nlinarith)
  have hpos : 0 < Real.sqrt (1 + x ^ 2) := by linarith
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

/-- δ² = 2α/ω = α · 86400/π for the daily wave; concrete α = 1.4/(2300·880). -/
theorem concrete_depth :
    0.1379 < Real.sqrt (1.4 / (2300 * 880) * 86400 / Real.pi) ∧
    Real.sqrt (1.4 / (2300 * 880) * 86400 / Real.pi) < 0.1380 := by
  have h1 := Real.pi_gt_d6; have h2 := Real.pi_lt_d6
  have hp : 0 < Real.pi := Real.pi_pos
  constructor
  · apply (Real.lt_sqrt (by norm_num)).mpr
    rw [lt_div_iff₀ hp]; nlinarith
  · apply (Real.sqrt_lt' (by norm_num)).mpr
    rw [div_lt_iff₀ hp]; nlinarith

/-- Time lag through 0.3 m: (L/δ)/ω in hours, with δ ∈ (0.1379, 0.1380). -/
theorem wall_lag (d : ℝ) (hd1 : 0.1379 < d) (hd2 : d < 0.1380) :
    8.2 < 0.3 / d * 86400 / (2 * Real.pi) / 3600 ∧ 0.3 / d * 86400 / (2 * Real.pi) / 3600 < 8.4 := by
  have h1 := Real.pi_gt_d6; have h2 := Real.pi_lt_d6
  have hd : 0 < d := by linarith
  have hp : 0 < 2 * Real.pi := by linarith
  have e : 0.3 / d * 86400 / (2 * Real.pi) / 3600 = 7.2 / (d * (2 * Real.pi)) := by
    field_simp; ring
  rw [e]
  have hq : 0 < d * (2 * Real.pi) := by positivity
  constructor
  · rw [lt_div_iff₀ hq]; nlinarith
  · rw [div_lt_iff₀ hq]; nlinarith

theorem contact_temperatures :
    (25.1 : ℝ) < (1100 * 33 + 1683 * 20) / (1100 + 1683) ∧ (1100 * 33 + 1683 * 20) / (1100 + 1683 : ℝ) < 25.2 ∧
    (30.1 : ℝ) < (1100 * 33 + 310 * 20) / (1100 + 310) ∧ (1100 * 33 + 310 * 20) / (1100 + 310 : ℝ) < 30.2 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

end WikiPhysics.ThermalMass
