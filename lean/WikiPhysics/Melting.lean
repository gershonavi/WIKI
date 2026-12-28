import WikiPhysics.Basic

/-!
# Melting — התכה

* `melting_point`: with ΔH, ΔS > 0 the free-energy difference ΔH − TΔS is positive below ΔH/ΔS and negative above.
* `clapeyron`: V₁dP − S₁dT = V₂dP − S₂dT gives (V₁ − V₂)dP = (S₁ − S₂)dT.
* `heating_100g`, `entropy_water`, `cryoscopic`, `skater`: worked numbers.
* `critical_nucleus`: the derivative of −(4/3)πr³g + 4πr²γ vanishes at r = 2γ/g.

**Experimental axiom**: Kelvin's 1850 measurement of the lowering of the melting point of ice at 16.8 atmospheres, 0.129 ± 0.006 °C; the value
(0.232 °F) is entered from memory and the bar is OURS. `kelvin_within_error_bar`: Clapeyron's equation falls in the bar.
`no_pressure_effect_excluded`: zero does not.

**Not checked:** Lindemann's rule, the Debye mean square amplitude, Richards' rule, table entries.
-/

namespace WikiPhysics.Melting

noncomputable section

theorem melting_point (dH dS T : ℝ) (hS : 0 < dS) :
    (T < dH / dS → 0 < dH - T * dS) ∧ (dH / dS < T → dH - T * dS < 0) := by
  constructor
  · intro h; rw [lt_div_iff₀ hS] at h; linarith
  · intro h; rw [div_lt_iff₀ hS] at h; linarith

theorem clapeyron (Vl Vs Sl Ss dP dT : ℝ) (h : Vl * dP - Sl * dT = Vs * dP - Ss * dT) :
    (Vl - Vs) * dP = (Sl - Ss) * dT := by linarith

theorem heating_100g : |0.1 * (2100 * 10 + 333550 + 4186 * 20) - (43827 : ℝ)| < 1 := by
  rw [abs_lt]; constructor <;> norm_num

theorem entropy_water : |6010 / 273.15 - (22.0 : ℝ)| < 0.01 := by rw [abs_lt]; constructor <;> norm_num

theorem cryoscopic : |R * 273.15 ^ 2 * 0.018015 / 6010 - 1.860| < 0.001 := by
  unfold R kB NA; rw [abs_lt]; constructor <;> norm_num

/-- slope dP/dT of the melting line of ice, Pa/K -/
def slope : ℝ := 333550 / (273.15 * (1 / 999.84 - 1 / 916.7))

theorem slope_value : |slope + 13.46e6| < 0.02e6 := by unfold slope; rw [abs_lt]; constructor <;> norm_num

theorem skater : |686 / 6e-4 / slope + 0.085| < 0.001 := by unfold slope; rw [abs_lt]; constructor <;> norm_num

theorem critical_nucleus (g s : ℝ) (hg : g ≠ 0) :
    HasDerivAt (fun r : ℝ => -(4 / 3 * Real.pi * r ^ 3 * g) + 4 * Real.pi * r ^ 2 * s) 0 (2 * s / g) := by
  have h3 := (((hasDerivAt_pow 3 (2 * s / g)).const_mul (4 / 3 * Real.pi)).mul_const g).neg
  have h2 := ((hasDerivAt_pow 2 (2 * s / g)).const_mul (4 * Real.pi)).mul_const s
  have h := h3.add h2
  convert h using 1
  push_cast
  first | (field_simp; done) | (field_simp; ring)

theorem nucleus_size : |2 * 0.033 / (333550 * 917 * 38 / 273.15) * 1e9 - (1.55 : ℝ)| < 0.01 := by
  rw [abs_lt]; constructor <;> norm_num

axiom kelvin_shift : ℝ
/-- °C at 16.8 atm (Kelvin 1850; our bar) -/
axiom kelvin_shift_bar : (pm 0.129 0.006).mem kelvin_shift

theorem kelvin_within_error_bar : (pm 0.129 0.006).mem (-(16.8 * 101325) / slope) := by
  unfold slope; constructor <;> norm_num [pm]

theorem no_pressure_effect_excluded : 0 < kelvin_shift := by
  obtain ⟨a, _⟩ := kelvin_shift_bar
  have h : (0 : ℝ) < 0.129 - 0.006 := by norm_num
  exact lt_of_lt_of_le h a

end

end WikiPhysics.Melting
