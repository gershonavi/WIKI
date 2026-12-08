import WikiPhysics.Basic

/-!
# Institut Laue–Langevin — the quantum bouncer

* Experimental axiom: classical turning point of the lowest gravitational quantum state of neutrons above a
  mirror, z₁ = 12.2 ± 1.8 (syst) ± 0.7 (stat) μm (Nesvizhevsky et al., Phys. Rev. D 67, 102002 (2003));
  errors combined: ±1.93 μm.
* Theory: z₁ = a₁ z₀ with a₁ = 2.33811 (first zero of Ai) and z₀ = (ħ²/(2m_n²g))^{1/3} = 5.8686 μm:
  13.72 μm — inside.
* Excluded: no quantization (threshold 0) and the second state (a₂ z₀ = 23.99 μm).
* Worked numbers: thermal neutron speed and wavelength, the reactor's fission rate.
-/

namespace WikiPhysics.LaueLangevin

axiom z1 : ℝ
axiom z1_measured : (pm 12.2 1.93).mem z1

theorem combined_error : (1.93 : ℝ) ^ 2 < 1.8 ^ 2 + 0.7 ^ 2 ∧ (1.8 : ℝ) ^ 2 + 0.7 ^ 2 < 1.94 ^ 2 := by
  constructor <;> norm_num

/-- z₀³ = ħ²/(2 m_n² g) in μm³. -/
theorem z0_cubed : (202.1 : ℝ) < (1.054571817e-34) ^ 2 / (2 * (1.67492750e-27) ^ 2 * 9.80665) * 1e18 ∧
    (1.054571817e-34) ^ 2 / (2 * (1.67492750e-27) ^ 2 * 9.80665) * 1e18 < (202.2 : ℝ) := by
  constructor <;> norm_num

/-- If z₀³ ∈ (202.1, 202.2) then z₀ ∈ (5.868, 5.870), so z₁ = 2.33811 z₀ ∈ (13.72, 13.73). -/
theorem theory_within_error_bar (z0 : ℝ) (hz : 0 < z0) (h1 : 202.1 < z0 ^ 3) (h2 : z0 ^ 3 < 202.2) :
    (pm 12.2 1.93).mem (2.33811 * z0) := by
  have lo : 5.868 < z0 := by
    by_contra h; push_neg at h
    have : z0 ^ 3 ≤ 5.868 ^ 3 := pow_le_pow_left₀ (le_of_lt hz) h 3
    norm_num at this; linarith
  have hi : z0 < 5.870 := by
    by_contra h; push_neg at h
    have : (5.870:ℝ) ^ 3 ≤ z0 ^ 3 := pow_le_pow_left₀ (by norm_num) h 3
    norm_num at this; linarith
  constructor
  · change (12.2:ℝ) - 1.93 ≤ _; linarith
  · change _ ≤ (12.2:ℝ) + 1.93; linarith

theorem no_quantization_excluded : ¬ (pm 12.2 1.93).mem 0 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem second_state_excluded : ¬ (pm 12.2 1.93).mem (4.08795 * 5.868) := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

/-- Thermal neutron at 293.15 K: v² = 2kT/m, v ∈ (2198, 2199) m/s; λ = h/(m v) ∈ (1.799, 1.800) Å. -/
theorem thermal : (2198 : ℝ) ^ 2 < 2 * kB * 293.15 / 1.67492750e-27 ∧ 2 * kB * 293.15 / 1.67492750e-27 < (2199 : ℝ) ^ 2 ∧
    1.799e-10 < h / (1.67492750e-27 * 2198.4) ∧ h / (1.67492750e-27 * 2198.4) < 1.800e-10 := by
  unfold kB h; refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- 58.3 MW at 200 MeV per fission: 1.82 × 10¹⁸ fissions per second. -/
theorem fission_rate : (1.81e18 : ℝ) < 58.3e6 / (200 * 1.602176634e-13) ∧ (58.3e6 / (200 * 1.602176634e-13) : ℝ) < 1.82e18 := by
  constructor <;> norm_num

end WikiPhysics.LaueLangevin
