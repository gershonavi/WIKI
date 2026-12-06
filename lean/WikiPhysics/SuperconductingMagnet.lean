import WikiPhysics.Basic

/-!
# Superconducting magnet — worked numbers

* LHC dipole: B = p/(e ρ) = 7000 GeV/c ÷ (0.299792458 × 2803.95 m) ≈ 8.33 T;
* magnetic pressure B²/(2μ₀) at 8.33 T ≈ 27.6 MPa;
* stored energy ½LI² of one dipole (98.7 mH, 11 850 A) ≈ 6.93 MJ; a 154-dipole sector ≈ 1.07 GJ,
  discharged through 0.15 Ω with τ = L/R ≈ 101 s;
* an MRI magnet storing 4 MJ at 400 A: L = 2E/I² = 50 H; a 30-minute ramp needs L dI/dt ≈ 11 V;
  quenching it boils ≈ 1540 litres of liquid helium (2.6 kJ per litre);
* the same winding in copper (30 km, 2 mm², ρ = 1.7 × 10⁻¹⁰ Ω m at 4 K): R = 2.55 Ω, τ ≈ 20 s;
* File & Mills (1963): persistent-current decay time ≥ 10⁵ years, i.e. a decay rate
  Γ = R/L = 0 ± 3.17 × 10⁻¹³ s⁻¹. Zero resistance is inside the bar; copper (Γ = 0.051 s⁻¹) is excluded,
  and the bound caps the joint resistance of a 50 H magnet below 1.6 × 10⁻¹¹ Ω.
-/

namespace WikiPhysics.SuperconductingMagnet

theorem lhc_field : (8.32 : ℝ) < 7000 / (0.299792458 * 2803.95) ∧ (7000 : ℝ) / (0.299792458 * 2803.95) < 8.33 := by
  constructor <;> norm_num

theorem magnetic_pressure : (2.76e7 : ℝ) < 8.33 ^ 2 / (2 * 1.25663706127e-6) ∧
    (8.33 : ℝ) ^ 2 / (2 * 1.25663706127e-6) < 2.77e7 := by
  constructor <;> norm_num

theorem dipole_energy : (6.92e6 : ℝ) < 1/2 * 0.0987 * 11850 ^ 2 ∧ (1/2 : ℝ) * 0.0987 * 11850 ^ 2 < 6.94e6 := by
  constructor <;> norm_num

theorem sector_energy : (1.06e9 : ℝ) < 154 * (1/2 * 0.0987 * 11850 ^ 2) ∧ (154 : ℝ) * (1/2 * 0.0987 * 11850 ^ 2) < 1.07e9 := by
  constructor <;> norm_num

theorem sector_tau : (101 : ℝ) < 154 * 0.0987 / 0.15 ∧ (154 : ℝ) * 0.0987 / 0.15 < 102 := by
  constructor <;> norm_num

theorem mri_inductance : 2 * (4e6 : ℝ) / 400 ^ 2 = 50 := by norm_num
theorem mri_ramp : (11 : ℝ) < 50 * (400 / 1800) ∧ (50 : ℝ) * (400 / 1800) < 11.2 := by
  constructor <;> norm_num
theorem helium_boiloff : (1538 : ℝ) < 4e6 / 2.6e3 ∧ (4e6 : ℝ) / 2.6e3 < 1539 := by
  constructor <;> norm_num

/-- Copper: R = ρℓ/A = 2.55 Ω, τ = L/R ∈ (19.6, 19.7) s, rate 0.051 s⁻¹. -/
theorem copper_R : (1.7e-10 : ℝ) * 30000 / 2e-6 = 2.55 := by norm_num
theorem copper_tau : (19.6 : ℝ) < 50 / 2.55 ∧ (50 : ℝ) / 2.55 < 19.7 := by
  constructor <;> norm_num

/-- File & Mills: decay rate Γ = 0 ± 1/(10⁵ yr) = 0 ± 3.17e-13 s⁻¹. -/
axiom decay_rate_exp : ℝ
axiom decay_rate_measured : (pm 0 3.17e-13).mem decay_rate_exp

theorem bound_value : (3.16e-13 : ℝ) < 1 / (1e5 * 3.15576e7) ∧ 1 / (1e5 * (3.15576e7 : ℝ)) < 3.17e-13 := by
  constructor <;> norm_num

theorem zero_resistance_within_error_bar : (pm 0 3.17e-13).mem 0 := by
  constructor <;> norm_num

theorem copper_excluded : ¬ (pm 0 3.17e-13).mem (2.55 / 50) := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

/-- Any joint resistance R with R/50 inside the bar is below 1.6e-11 Ω. -/
theorem joint_bound (R : ℝ) (h : (pm 0 3.17e-13).mem (R / 50)) : R < 1.6e-11 := by
  obtain ⟨_, h2⟩ := h
  change R / 50 ≤ (0:ℝ) + 3.17e-13 at h2
  linarith

end WikiPhysics.SuperconductingMagnet
