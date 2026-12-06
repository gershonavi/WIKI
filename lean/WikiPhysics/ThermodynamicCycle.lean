import WikiPhysics.Basic

/-!
# Thermodynamic cycle — a single-spin Otto engine, and the classic worked cycles

* Experimental axiom: efficiency of a quantum Otto engine with one ¹³C nuclear spin as working medium
  (Peterson et al., Phys. Rev. Lett. 123, 240601 (2019)): η = 0.42 ± 0.06 at maximum power,
  energy gaps 2.0 kHz (cold stroke) and 3.6 kHz (hot stroke).
* Theory: Otto cycle, η = 1 − ν₁/ν₂ = 0.444 — inside.
* Excluded: Carnot efficiency between the spin temperatures (1 − 6.6/21.5 = 0.693), and no work (0).
* Worked numbers: rectangle cycle, air-standard Otto (r = 8 and r = 10), Carnot COP of a heat pump and a
  freezer, first law over a cycle, Stirling regenerator cancellation.
-/

namespace WikiPhysics.ThermodynamicCycle

/-- Peterson et al. 2019: η = 0.42 ± 0.06. -/
axiom eta_spin : ℝ
axiom eta_spin_measured : (pm 0.42 0.06).mem eta_spin

theorem otto_within_error_bar : (pm 0.42 0.06).mem (1 - 2.0 / 3.6) := by
  constructor <;> norm_num

theorem carnot_excluded : ¬ (pm 0.42 0.06).mem (1 - 6.6 / 21.5) := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem no_work_excluded : ¬ (pm 0.42 0.06).mem 0 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

/-- The quantum Otto cycle is an engine only while ν₂/ν₁ < T₂/T₁; at equality it reaches Carnot. -/
theorem otto_meets_carnot (T1 T2 : ℝ) (h1 : T1 ≠ 0) (h2 : T2 ≠ 0) : 1 - 1 / (T2 / T1) = 1 - T1 / T2 := by
  field_simp

/-- Rectangle cycle: W = p_A (v₂ − v₁) + p_C (v₁ − v₂) = (p_A − p_C)(v₂ − v₁). -/
theorem rectangle (pA pC v1 v2 : ℝ) : pA * (v2 - v1) + pC * (v1 - v2) = (pA - pC) * (v2 - v1) := by ring

theorem rectangle_example : ((300e3 : ℝ) - 100e3) * (3e-3 - 1e-3) = 400 := by norm_num

/-- Air-standard Otto: q_in = c_v (T₃ − T₂), q_out = c_v (T₄ − T₁), T₂ = T₁ x, T₃ = T₄ x with x = r^(γ−1):
η = 1 − 1/x, independent of the temperatures. -/
theorem otto_efficiency (cv T1 T4 x : ℝ) (hx : x ≠ 0) (hc : cv ≠ 0) (hT : T4 - T1 ≠ 0) :
    1 - cv * (T4 - T1) / (cv * (T4 * x - T1 * x)) = 1 - 1 / x := by
  have : cv * (T4 * x - T1 * x) = cv * (T4 - T1) * x := by ring
  rw [this]; field_simp

/-- r = 10, γ = 1.4: x = 10^0.4 satisfies x⁵ = 100, so 2.5063 < x < 2.5189 and η ≈ 0.602. -/
theorem otto_r10 (x : ℝ) (hx : 0 < x) (h5 : x ^ 5 = 100) : 0.601 < 1 - 1 / x ∧ 1 - 1 / x < 0.603 := by
  have lo : 2.5063 < x := by
    by_contra h; push_neg at h
    have : x ^ 5 ≤ (2.5063 : ℝ) ^ 5 := pow_le_pow_left₀ hx.le h 5
    norm_num at this; linarith
  have hi : x < 2.5189 := by
    by_contra h; push_neg at h
    have : (2.5189 : ℝ) ^ 5 ≤ x ^ 5 := pow_le_pow_left₀ (by norm_num) h 5
    norm_num at this; linarith
  constructor
  · rw [show (1 : ℝ) - 1 / x = (x - 1) / x by field_simp, lt_div_iff₀ hx]; nlinarith
  · rw [show (1 : ℝ) - 1 / x = (x - 1) / x by field_simp, div_lt_iff₀ hx]; nlinarith

theorem otto_r8_temperatures : (797.5e3 : ℝ) < 718 * (1800 - 689.219) ∧ (718 : ℝ) * (1800 - 689.219) < 797.6e3 := by
  constructor <;> norm_num

theorem heat_pump_cop : (6.95 : ℝ) < 278.15 / (318.15 - 278.15) ∧ (318.15 : ℝ) / (318.15 - 278.15) = 1 + 278.15 / (318.15 - 278.15) ∧
    (4.81 : ℝ) < 255.15 / (308.15 - 255.15) ∧ (255.15 : ℝ) / (308.15 - 255.15) < 4.82 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Stirling: heat into the left isochore c_v (T_H − T_C) equals heat out of the right one. -/
theorem stirling_regenerator (cv TH TC : ℝ) : cv * (TH - TC) + cv * (TC - TH) = 0 := by ring

end WikiPhysics.ThermodynamicCycle
