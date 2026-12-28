import Mathlib

/-!
# Liquid — נוזל

**Experimental axioms:** isothermal compressibility of water at 25 °C, 4.525e-10 Pa⁻¹, and the speed of sound, 1496.7 m/s (standard tables, quoted from
memory). The bars, 0.1 % and 0.1 m/s, are **ours** and much wider than the published uncertainties.
* `sound_within_error_bar`: with ρ = 997.05 kg/m³ and γ = 1.0107 the relation ρ c² κ_T = γ holds for these intervals: c² from the compressibility
  lies between 1495.9² and 1497.6², an interval that contains the measured speed.
* `isothermal_outside_error_bar`: with κ_T in place of κ_S the speed would be below 1490 m/s.

Theory: `newton_laplace` (momentum and volume balance), `laplace_pressure`, `critical_radius`, `nucleation`, `hydraulic`, `capillary`, `phase_rule_boiling` (arithmetic of the Everest
example), `diffusion_time`, `stokes_einstein`, `neighbours`.

**Not checked:** the pair distribution function (the curves of the figure are schematic), the phase data, the models of viscosity.
-/

namespace WikiPhysics.LiquidMain

noncomputable section

axiom kT : ℝ
/-- in 1e-10 Pa⁻¹ -/
axiom kT_bar : 4.5205 ≤ kT ∧ kT ≤ 4.5295
axiom cW : ℝ
/-- m/s -/
axiom cW_bar : 1496.6 ≤ cW ∧ cW ≤ 1496.8

/-- c² from the compressibility -/
def c2 : ℝ := 1.0107 / (997.05 * (kT * 1e-10))

theorem sound_within_error_bar : (1495.9 : ℝ) ^ 2 < c2 ∧ c2 < (1497.6 : ℝ) ^ 2 ∧ (1495.9 : ℝ) ^ 2 < cW ^ 2 ∧ cW ^ 2 < (1497.6 : ℝ) ^ 2 := by
  obtain ⟨a, b⟩ := kT_bar
  obtain ⟨d, f⟩ := cW_bar
  have hk : 0 < kT := by linarith
  have hp : 0 < 997.05 * (kT * 1e-10) := by positivity
  unfold c2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ hp]; norm_num; linarith
  · rw [div_lt_iff₀ hp]; norm_num; linarith
  · nlinarith
  · nlinarith

theorem isothermal_outside_error_bar : 1 / (997.05 * (kT * 1e-10)) < (1490 : ℝ) ^ 2 := by
  obtain ⟨a, b⟩ := kT_bar
  have hk : 0 < kT := by linarith
  have hp : 0 < 997.05 * (kT * 1e-10) := by positivity
  rw [div_lt_iff₀ hp]; norm_num; linarith

/-- ΔP = ρ c u and u/c = κ ΔP give ρ c² κ = 1 -/
theorem newton_laplace (dP rho c u k : ℝ) (hu : u ≠ 0) (hc : c ≠ 0) (momentum : dP = rho * c * u) (volume : u / c = k * dP) :
    rho * c ^ 2 * k = 1 := by
  have h : u = k * dP * c := by rw [← volume]; field_simp
  rw [momentum] at h
  have h2 : u * (rho * c ^ 2 * k - 1) = 0 := by linear_combination -h
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact absurd h3 hu
  · linarith

theorem laplace_pressure (dP g r dr : ℝ) (hr : r ≠ 0) (hdr : dr ≠ 0)
    (work : dP * (4 * Real.pi * r ^ 2 * dr) = g * (8 * Real.pi * r * dr)) : dP = 2 * g / r := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h : (4 * Real.pi * r * dr) * (dP * r - 2 * g) = 0 := by linear_combination work
  have h2 : dP * r - 2 * g = 0 := by
    rcases mul_eq_zero.mp h with h3 | h3
    · exact absurd h3 (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hpi) hr) hdr)
    · exact h3
  rw [eq_div_iff hr]; linarith

/-- the critical radius r* = 2γ/Δg makes the derivative of 4πr²γ − (4/3)πr³Δg vanish -/
theorem critical_radius (g D : ℝ) (hD : D ≠ 0) : 8 * Real.pi * (2 * g / D) * g - 4 * Real.pi * (2 * g / D) ^ 2 * D = 0 := by
  field_simp
  ring

theorem nucleation : |2 * 0.03 / (3.06e8 * 40 / 273.15) * 1e9 - (1.339 : ℝ)| < 0.001 ∧ |1389.35 / 2.8 - (496.2 : ℝ)| < 0.01 := by
  constructor <;> (rw [abs_lt]; constructor <;> norm_num)

theorem hydraulic : (100 : ℝ) / 2 * 200 = 10000 := by norm_num

theorem capillary : |2 * 0.0728 / (1000 * 9.81 * 1e-4) - (0.1484 : ℝ)| < 0.0001 ∧ |2 * 0.0728 / 1e-3 - (145.6 : ℝ)| < 0.001 := by
  constructor <;> (rw [abs_lt]; constructor <;> norm_num)

/-- 1/T₂ = 1/373.15 + R ln 3/L with ln 3 = 1.0986 -/
theorem phase_rule_boiling : |1 / (1 / 373.15 + 8.314 * 1.0986 / 40700) - (344.3 : ℝ)| < 0.1 := by
  rw [abs_lt]; constructor <;> norm_num

theorem diffusion_time : |(3e-10 : ℝ) ^ 2 / (6 * 2.3e-9) - 6.52e-12| < 0.01e-12 := by rw [abs_lt]; constructor <;> norm_num

theorem stokes_einstein : |1.380649e-23 * 298.15 / (6 * 3.14159 * 0.89e-3 * 1.4e-10) - (1.75e-9 : ℝ)| < 0.01e-9 := by
  rw [abs_lt]; constructor <;> norm_num

theorem neighbours : |2 * 6.43 / 0.998 - (12.9 : ℝ)| < 0.02 := by rw [abs_lt]; constructor <;> norm_num

end

end WikiPhysics.LiquidMain
