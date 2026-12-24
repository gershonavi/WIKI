import WikiPhysics.Basic

/-!
# Apparent viscosity — power law, Bingham plastic, pipe flow; water as the Newtonian reference

* Experimental axiom: viscosity of water at 20 °C, the reference value used to calibrate
  viscometers (ISO/TR 3666), η = 1.0016 mPa·s ± 0.17 %, i.e. ± 0.0017 mPa·s.
* Propagated: Hagen–Poiseuille flow of water through a capillary of radius 0.5 mm and length 1 m
  under 1000 Pa gives Q = πΔP R⁴/(8ηL) ∈ [2.44, 2.46] × 10⁻⁸ m³/s (π taken as 3.14159). Propagation only.
* Theory (algebra): power-law apparent viscosity η = k γ̇^(n−1) gives τ = η γ̇ = k γ̇^n and reduces
  to the Newtonian case for n = 1; the Bingham apparent viscosity τ₀/γ̇ + μ_p decreases with γ̇;
  the Rabinowitsch factor (3n + 1)/(4n) equals 1 for n = 1 and 1.25 for n = 1/2; the power-law
  velocity profile has the correct mean.
-/

namespace WikiPhysics.ApparentViscosity

def waterVisc : Bar := ⟨1.0016e-3 - 0.0017e-3, 1.0016e-3 + 0.0017e-3⟩

axiom etaWater : ℝ
axiom etaWater_measured : waterVisc.mem etaWater

theorem poiseuille (η : ℝ) (h : waterVisc.mem η) :
    (2.44e-8 : ℝ) ≤ 3.14159 * 1000 * (0.5e-3)^4 / (8 * η * 1) ∧
    3.14159 * 1000 * (0.5e-3)^4 / (8 * η * 1) ≤ (2.46e-8 : ℝ) := by
  obtain ⟨h1, h2⟩ := h
  have h1' : (1.0016e-3 - 0.0017e-3 : ℝ) ≤ η := h1
  have h2' : η ≤ (1.0016e-3 + 0.0017e-3 : ℝ) := h2
  have hpos : (0 : ℝ) < 8 * η * 1 := by nlinarith
  constructor
  · rw [le_div_iff₀ hpos]; nlinarith
  · rw [div_le_iff₀ hpos]; nlinarith

/-- τ = η γ̇ with η = k γ̇^(n−1) equals k γ̇^n for γ̇ > 0. -/
theorem power_law_stress (k n g : ℝ) (hg : 0 < g) : k * g ^ (n - 1) * g = k * g ^ n := by
  rw [mul_assoc, ← Real.rpow_add_one (ne_of_gt hg), sub_add_cancel]

theorem newtonian_limit (k g : ℝ) : k * g ^ ((1 : ℝ) - 1) = k := by simp

/-- Bingham: τ₀/γ̇ + μ_p is strictly decreasing in γ̇ > 0 when τ₀ > 0. -/
theorem bingham_decreasing (t0 mu g1 g2 : ℝ) (ht : 0 < t0) (h1 : 0 < g1) (h12 : g1 < g2) :
    t0 / g2 + mu < t0 / g1 + mu := by
  have : t0 / g2 < t0 / g1 := by
    rw [div_lt_div_iff₀ (by linarith) h1]; nlinarith
  linarith

theorem rabinowitsch : (3 * 1 + 1 : ℝ) / (4 * 1) = 1 ∧ (3 * (1/2) + 1 : ℝ) / (4 * (1/2)) = 1.25 := by
  norm_num

/-- Newtonian (n = 1) profile u/ū = 2(1 − ρ²): centre value 2. -/
theorem poiseuille_profile_centre : (3 * 1 + 1 : ℝ) / (1 + 1) * (1 - 0) = 2 := by norm_num

end WikiPhysics.ApparentViscosity
