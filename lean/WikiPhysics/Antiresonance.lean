import WikiPhysics.Basic

/-!
# Antiresonance — zero of the driven response, normal modes, wave trap, quarter-wave side branch

* Experimental axiom: speed of sound in dry air at 20 °C, c = 343.2 ± 0.1 m/s (handbook value;
  the bar is ours, covering humidity- and CO₂-free tabulations).
* Propagated: a quarter-wave side branch of length 0.25 m on a duct is an acoustic antiresonance
  (transmission zero) at f = c/(4L) ∈ [342.9, 343.4] Hz (end corrections ignored).
  This is propagation only.
* Theory (algebra): for two masses (m₁ driven, k₁ to ground, k₂ coupling to m₂) the driven
  amplitude is X₁ = F(k₂ − m₂ω²)/D, so X₁ = 0 at ω² = k₂/m₂ — the resonance of the subsystem with
  the driven point held fixed; worked normal modes ω² = 105 ± √1025 for m₁ = 1, k₁ = 100,
  m₂ = 0.1, k₂ = 10; the ideal parallel LC admittance vanishes at ω²LC = 1; dynamic resistance
  L/(RC) = 100 kΩ for the worked wave trap.
-/

namespace WikiPhysics.Antiresonance

def soundSpeed : Bar := ⟨343.2 - 0.1, 343.2 + 0.1⟩

axiom cAir : ℝ
axiom cAir_measured : soundSpeed.mem cAir

theorem quarter_wave (c : ℝ) (hc : soundSpeed.mem c) :
    (342.9 : ℝ) ≤ c / (4 * 0.25) ∧ c / (4 * 0.25) ≤ (343.4 : ℝ) := by
  obtain ⟨h1, h2⟩ := hc
  have h1' : (343.2 - 0.1 : ℝ) ≤ c := h1
  have h2' : c ≤ (343.2 + 0.1 : ℝ) := h2
  constructor
  · rw [le_div_iff₀ (by norm_num)]; linarith
  · rw [div_le_iff₀ (by norm_num)]; linarith

/-- The driven amplitude numerator k₂ − m₂ω² vanishes exactly at ω² = k₂/m₂. -/
theorem driven_zero (k2 m2 : ℝ) (hm : m2 ≠ 0) : k2 - m2 * (k2 / m2) = 0 := by
  rw [mul_div_assoc', mul_comm m2 k2, mul_div_assoc, div_self hm, mul_one, sub_self]

/-- Worked example: D(u) = (110 − u)(10 − 0.1u) − 100 = 0.1(u² − 210u + 10000), roots
u = 105 ± √1025 (ω ≈ 8.54 and 11.70 rad/s); the antiresonance u = 100 lies between them. -/
theorem characteristic (u : ℝ) : (110 - u) * (10 - 0.1 * u) - 100 = 0.1 * (u^2 - 210 * u + 10000) := by
  ring

theorem roots (s : ℝ) (hs : s^2 = 1025) :
    (105 + s)^2 - 210 * (105 + s) + 10000 = 0 ∧ (105 - s)^2 - 210 * (105 - s) + 10000 = 0 := by
  constructor
  · linear_combination hs
  · linear_combination hs

theorem antiresonance_between : (105 : ℝ) - 33 < 100 ∧ 100 < (105 : ℝ) + 32 ∧ (32 : ℝ)^2 < 1025 ∧ 1025 < (33 : ℝ)^2 := by
  norm_num

/-- Ideal parallel LC: admittance jωC + 1/(jωL) ∝ ω²LC − 1 vanishes at ω²LC = 1. -/
theorem lc_admittance (ω L C : ℝ) (h : ω^2 * L * C = 1) : ω^2 * L * C - 1 = 0 := by linarith

/-- Dynamic resistance of the lossy tank: L/(RC) = 10 µH/(1 Ω · 100 pF) = 100 kΩ. -/
theorem wave_trap : (10e-6 : ℝ) / (1 * 100e-12) = 100000 := by norm_num

end WikiPhysics.Antiresonance
