import WikiPhysics.Basic

/-!
# Specific acoustic impedance (עכבה אקוסטית סגולית)

* **Experimental axiom (our bar).** The characteristic impedance of dry air at 20 °C and
  101 325 Pa, from tabulated measured density 1.204 kg/m³ and sound speed 343.2 m/s:
  ρc = 413.2 rayl. The bar ±1.0 rayl is **ours** (it covers the spread of handbook values
  and humidity effects of order 0.1–0.2 %); it is not a published uncertainty.
* **Theory.** For an ideal gas `z₀ = p √(γ M/(R T))`; with γ = 1.4, M = 0.028965 kg/mol,
  T = 293.15 K this is 413.3 rayl. `air_within_error_bar` proves it lies in the bar.
* **Algebra.** Energy conservation at a boundary, `R_I + T_I = 1`; the air–water
  intensity transmission `T_I ≈ 1.12 × 10⁻³`; the quarter-wave matching impedance
  `√(1.63 · 30) ≈ 7.0` MRayl.
-/

namespace WikiPhysics.SpecificAcousticImpedance

/-- Measured characteristic impedance of air at 20 °C (rayl). -/
axiom z_air : ℝ
/-- Our bar: 413.2 ± 1.0 rayl. -/
axiom z_air_bar : (pm 413.2 1.0).mem z_air

/-- Ideal-gas prediction p √(γ M/(R T)), written as √(p² γ M/(R T)). -/
noncomputable def z_theory : ℝ :=
  Real.sqrt ((101325:ℝ) ^ 2 * 1.4 * 0.028965 / (8.314462618 * 293.15))

theorem air_within_error_bar : (pm 413.2 1.0).mem z_theory := by
  unfold z_theory
  have h1 : (412.2:ℝ) < Real.sqrt ((101325:ℝ) ^ 2 * 1.4 * 0.028965 / (8.314462618 * 293.15)) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : Real.sqrt ((101325:ℝ) ^ 2 * 1.4 * 0.028965 / (8.314462618 * 293.15)) < 414.2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  refine ⟨?_, ?_⟩
  · show (413.2:ℝ) - 1.0 ≤ _
    linarith
  · show _ ≤ (413.2:ℝ) + 1.0
    linarith

/-- R_I + T_I = 1 at normal incidence. -/
theorem energy_conservation (z1 z2 : ℝ) (h : z1 + z2 ≠ 0) :
    ((z2 - z1) / (z2 + z1)) ^ 2 + 4 * z1 * z2 / (z1 + z2) ^ 2 = 1 := by
  rw [show z2 + z1 = z1 + z2 from add_comm _ _]
  rw [div_pow, div_add_div_same, div_eq_one_iff_eq (pow_ne_zero 2 h)]
  ring

theorem air_water_transmission :
    (1.11e-3:ℝ) < 4 * 413 * 1.48e6 / (413 + 1.48e6) ^ 2 ∧
    (4:ℝ) * 413 * 1.48e6 / (413 + 1.48e6) ^ 2 < 1.12e-3 := by
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

theorem matching_layer : (6.99:ℝ) < Real.sqrt (1.63 * 30) ∧ Real.sqrt (1.63 * 30) < 7.0 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

end WikiPhysics.SpecificAcousticImpedance
