import WikiPhysics.Basic

/-!
# Vertical pressure variation — hydrostatics on Mount Everest

* Experimental axiom: annual mean pressure at the Balcony weather station (8430 m) on Everest,
  355 ± 6 hPa (Szymczak & Błażejczyk, Front. Physiol. 12, 765631 (2021), Table 3; the ± is the
  standard deviation of the station record).
* Theory: isothermal hydrostatics from the South Col (377 hPa, 7945 m) with T̄ = 250.65 K, g = 9.77:
  p = 377 exp(−485/H), H = R_s T/g — between 352.1 and 353.8 hPa, inside.
* Excluded: incompressible air (318.7 hPa) and an isothermal 288 K atmosphere from sea level (372.9 hPa).
-/

namespace WikiPhysics.VerticalPressure

axiom pBalcony : ℝ
axiom pBalcony_measured : (pm 355 6).mem pBalcony

noncomputable def a : ℝ := 485 / (287.05 * 250.65 / 9.77)

theorem isothermal_within_error_bar : (pm 355 6).mem (377 * Real.exp (-a)) := by
  have ha : (0.0658 : ℝ) < a ∧ a < 0.0659 := by unfold a; constructor <;> norm_num
  have h1 : 1 - a ≤ Real.exp (-a) := by have := Real.add_one_le_exp (-a); linarith
  have h2 : 1 + a ≤ Real.exp a := by have := Real.add_one_le_exp a; linarith
  have h3 : Real.exp (-a) * Real.exp a = 1 := by rw [← Real.exp_add]; simp
  have hp : 0 < Real.exp (-a) := Real.exp_pos _
  constructor
  · change (355:ℝ) - 6 ≤ _; nlinarith
  · change _ ≤ (355:ℝ) + 6; nlinarith

theorem incompressible_excluded : ¬ (pm 355 6).mem (377 - 1.225 * 9.81 * 485 / 100) := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem sea_level_isothermal_excluded : ¬ (pm 355 6).mem (1013.25 * Real.exp (-(8430 / 8434.4))) := by
  rintro ⟨_, h⟩; change _ ≤ (355:ℝ) + 6 at h
  have e1 := Real.exp_one_lt_d9
  have hx : Real.exp (-(8430 / 8434.4)) * Real.exp 1 = Real.exp (1 - 8430 / 8434.4) := by
    rw [← Real.exp_add]; ring_nf
  have hy : 1 + (1 - 8430 / 8434.4 : ℝ) ≤ Real.exp (1 - 8430 / 8434.4) := by
    have := Real.add_one_le_exp (1 - 8430 / 8434.4 : ℝ); linarith
  have hp : 0 < Real.exp (-(8430 / 8434.4 : ℝ)) := Real.exp_pos _
  nlinarith

/-- Water: 9810 Pa per metre; 10 m of water ≈ one atmosphere; Pascal's barrel lid force 49 kN. -/
theorem examples : (1000 : ℝ) * 9.81 * 10 = 98100 ∧ (98100 : ℝ) * 0.5 = 49050 ∧
    (1025 : ℝ) * 9.81 * 4000 = 40221000 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

end WikiPhysics.VerticalPressure
