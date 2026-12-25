import WikiPhysics.Basic

/-!
# Cauchy number (מספר קושי)

**Experimental axiom (with our bar):** the speed of sound in dry air at 20 °C and 1 atm,
`343.2 ± 0.5 m/s` — the bar is ours (the textbook value 343.2 m/s with a generous
tolerance covering humidity/CO₂ variations), not a published uncertainty.
`laplace_within_error_bar`: the adiabatic (Laplace) prediction `√(γp/ρ)` with `γ = 1.4`,
`p = 101325 Pa`, `ρ = 1.2041 kg/m³` lies inside the bar; `newton_outside_error_bar`: the
isothermal (Newton) value `√(p/ρ) ≈ 290 m/s` lies outside.

Exact checks:
* `cauchy_eq_mach_sq`: with `c² = K/ρ`, `Ca = ρu²/K = (u/c)²`;
* `density_change`: stagnation `Δp = ρu²/2` gives `Δρ/ρ = Δp/K = Ca/2`;
* `mach03`: at `M = 0.3`, `Ca/2 = 0.045` (vs the exact isentropic 0.0456);
* `water_cauchy`: water at 5 m/s, `K = 2.2 GPa`: `Ca ∈ (1.13, 1.14)·10⁻⁵`;
* `joukowsky`: `ρcΔu = 1000·1483·2 = 2.966 MPa`;
* `korteweg`: pipe elasticity `c/√(1 + KD/(Ee))` with `KD/(Ee) = 0.22` gives a wave speed in
  (1342, 1343) m/s.
-/

namespace WikiPhysics.CauchyNumber

theorem cauchy_eq_mach_sq (ρ u K c : ℝ) (hρ : ρ ≠ 0) (hc : c ≠ 0) (hK : c ^ 2 = K / ρ) :
    ρ * u ^ 2 / K = (u / c) ^ 2 := by
  have hK' : K = ρ * c ^ 2 := by field_simp at hK; linarith
  rw [hK']
  field_simp

theorem density_change (ρ u K : ℝ) (hK : K ≠ 0) : (ρ * u ^ 2 / 2) / K = (ρ * u ^ 2 / K) / 2 := by
  field_simp

theorem mach03 : (0.3:ℝ) ^ 2 / 2 = 0.045 := by norm_num

axiom sound_speed : ℝ
noncomputable def soundBar : WikiPhysics.Bar := WikiPhysics.pm 343.2 0.5
axiom sound_speed_bar : soundBar.mem sound_speed

theorem laplace_within_error_bar : soundBar.mem (Real.sqrt (1.4 * 101325 / 1.2041)) := by
  show (343.2:ℝ) - 0.5 ≤ Real.sqrt (1.4 * 101325 / 1.2041) ∧ Real.sqrt (1.4 * 101325 / 1.2041) ≤ 343.2 + 0.5
  constructor
  · apply Real.le_sqrt_of_sq_le; norm_num
  · rw [Real.sqrt_le_left (by norm_num)]; norm_num

theorem newton_outside_error_bar : Real.sqrt (101325 / 1.2041) < (343.2:ℝ) - 0.5 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem water_cauchy : (1.13e-5:ℝ) < 1000 * 5 ^ 2 / 2.2e9 ∧ (1000:ℝ) * 5 ^ 2 / 2.2e9 < 1.14e-5 := by
  constructor <;> norm_num

theorem joukowsky : (1000:ℝ) * 1483 * 2 = 2.966e6 := by norm_num

theorem korteweg :
    (1342:ℝ) < 1483 / Real.sqrt (1 + 2.2e9 * 0.1 / (200e9 * 0.005)) ∧
      1483 / Real.sqrt (1 + 2.2e9 * 0.1 / (200e9 * 0.005)) < (1343:ℝ) := by
  have h : (1:ℝ) + 2.2e9 * 0.1 / (200e9 * 0.005) = 1.22 := by norm_num
  rw [h]
  have s1 : (1.1045:ℝ) < Real.sqrt 1.22 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have s2 : Real.sqrt 1.22 < (1.1046:ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hp : 0 < Real.sqrt 1.22 := by linarith
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

end WikiPhysics.CauchyNumber
