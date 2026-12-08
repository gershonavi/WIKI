import WikiPhysics.Basic

/-!
# Horace Lamb — viscous damping of capillary waves

* Experimental axiom: spatial amplitude damping of 220 Hz capillary waves on water at 25 °C,
  δ = 0.235 ± 0.026 cm⁻¹ (Barik, Roy Chaudhuri, Roy & Kar, Meas. Sci. Technol. 17 (2006)).
* Theory (Lamb, Hydrodynamics §348–349): temporal damping γ = 2νk², spatial δ = γ/c_g, with k from
  ω² = gk + σk³/ρ: δ = 0.2267 cm⁻¹ — inside.
* Excluded: phase instead of group velocity (0.337 cm⁻¹), the factor 2 lost (0.113 cm⁻¹), inviscid (0).
* Worked identities: the dissipation integral ∫ 4μk⁴A² e^{2kz} dz = 2μk³A², energy E = ρω²a²/(2k).
-/

namespace WikiPhysics.HoraceLamb

axiom delta : ℝ
axiom delta_measured : (pm 0.235 0.026).mem delta

/-- k = 2964.7 m⁻¹ solves the capillary–gravity dispersion relation at ω = 2π · 220 = 1382.3 s⁻¹ to 0.1 %. -/
theorem dispersion_root :
    |(9.80665 * 2964.7 + 0.0720 * 2964.7 ^ 3 / 997.05) / 1382.3 ^ 2 - 1| < (0.001 : ℝ) := by
  rw [abs_lt]; constructor <;> norm_num

/-- c_g = (g + 3σk²/ρ)/(2ω) and δ = 2νk²/c_g in cm⁻¹. -/
theorem lamb_within_error_bar :
    (pm 0.235 0.026).mem (2 * 8.929e-7 * 2964.7 ^ 2 / ((9.80665 + 3 * 0.0720 * 2964.7 ^ 2 / 997.05) / (2 * 1382.3)) / 100) := by
  constructor <;> norm_num

theorem phase_velocity_excluded :
    ¬ (pm 0.235 0.026).mem (2 * 8.929e-7 * 2964.7 ^ 2 / (1382.3 / 2964.7) / 100) := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem factor_two_excluded :
    ¬ (pm 0.235 0.026).mem (8.929e-7 * 2964.7 ^ 2 / ((9.80665 + 3 * 0.0720 * 2964.7 ^ 2 / 997.05) / (2 * 1382.3)) / 100) := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem inviscid_excluded : ¬ (pm 0.235 0.026).mem 0 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

/-- Dissipation: d/dz (2μk³A² e^{2kz}) = 4μk⁴A² e^{2kz}; its value at z = 0 is 2μk³A². -/
theorem dissipation (μ k A z : ℝ) :
    HasDerivAt (fun z => 2 * μ * k ^ 3 * A ^ 2 * Real.exp (2 * k * z))
      (4 * μ * k ^ 4 * A ^ 2 * Real.exp (2 * k * z)) z := by
  have h := ((hasDerivAt_id z).const_mul (2 * k)).exp
  have h2 := h.const_mul (2 * μ * k ^ 3 * A ^ 2)
  convert h2 using 1
  · ext z; simp
  · simp; ring

/-- Energy balance d(a²)/dt = −(2μk aω²·2k/(ρω²)) a² gives γ_amp = 2νk²: (2μk ω²)/(ρω²/(2k)) /2 = 2(μ/ρ)k². -/
theorem damping_rate (μ ρ k ω : ℝ) (hρ : ρ ≠ 0) (hω : ω ≠ 0) (hk : k ≠ 0) :
    2 * μ * k * ω ^ 2 / (ρ * ω ^ 2 / (2 * k)) / 2 = 2 * (μ / ρ) * k ^ 2 := by
  field_simp; ring

end WikiPhysics.HoraceLamb
