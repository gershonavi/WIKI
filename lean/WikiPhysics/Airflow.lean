import WikiPhysics.Basic

/-!
# Airflow — duct Reynolds number, pipe profiles, fan laws, stack effect

* Experimental axiom: dynamic viscosity of air at 20 °C, 0.1 MPa, μ = 18.2 ± 0.2 µPa s
  (Lemmon & Jacobsen 2004, about 1 %).
* Propagated bar: a 0.3 m duct at 5 m/s (ρ = 1.204 kg/m³) has Re = ρvD/μ ∈ [9.8·10⁴, 1.004·10⁵],
  far above the laminar limit ≈ 2300 — airflow in building ducts is turbulent. Propagation only.
* Theory (algebra): for the Poiseuille profile u = u_max(1 − r²/R²) the area mean is u_max/2
  (from the antiderivative r²/2 − r⁴/(4R²)); for the 1/7 power law the ratio mean/max is
  2n²/((n+1)(2n+1)) = 49/60; fan laws: power ∝ N³, so half speed uses one eighth of the power.
* Numbers: stack effect over 10 m with outdoor 1.293 and indoor 1.205 kg/m³ gives 8.63 Pa;
  25 L/s into a 50 m³ room is 1.8 air changes per hour.
-/

namespace WikiPhysics.Airflow

def airViscosity : Bar := ⟨18.2e-6 - 0.2e-6, 18.2e-6 + 0.2e-6⟩

axiom mu : ℝ
axiom mu_measured : airViscosity.mem mu

theorem duct_reynolds (m : ℝ) (hm : airViscosity.mem m) :
    (9.8e4 : ℝ) ≤ 1.204 * 5 * 0.3 / m ∧ 1.204 * 5 * 0.3 / m ≤ (1.004e5 : ℝ) := by
  obtain ⟨h1, h2⟩ := hm
  have h1' : (18.2e-6 - 0.2e-6 : ℝ) ≤ m := h1
  have h2' : m ≤ (18.2e-6 + 0.2e-6 : ℝ) := h2
  have hpos : (0 : ℝ) < m := by linarith
  constructor
  · rw [le_div_iff₀ hpos]; nlinarith
  · rw [div_le_iff₀ hpos]; nlinarith

theorem duct_turbulent : (2300 : ℝ) < 9.8e4 := by norm_num

/-- Area mean of the Poiseuille profile: (2/R²)·∫₀ᴿ (1 − r²/R²) r dr = 1/2. -/
theorem poiseuille_mean (R : ℝ) (hR : R ≠ 0) :
    2 * (R ^ 2 / 2 - R ^ 4 / (4 * R ^ 2)) / R ^ 2 = 1 / 2 := by
  field_simp
  ring

theorem seventh_power_ratio : (2 * 7 ^ 2 : ℝ) / ((7 + 1) * (2 * 7 + 1)) = 49 / 60 := by norm_num

theorem fan_half_speed (P N : ℝ) : P * ((N / 2) / N) ^ 3 = P / 8 ∨ N = 0 := by
  by_cases h : N = 0
  · right; exact h
  · left; field_simp; ring

theorem stack_effect : (9.81 : ℝ) * 10 * (1.293 - 1.205) = 8.6328 := by norm_num

theorem air_changes : (25e-3 : ℝ) * 3600 / 50 = 1.8 := by norm_num

end WikiPhysics.Airflow
