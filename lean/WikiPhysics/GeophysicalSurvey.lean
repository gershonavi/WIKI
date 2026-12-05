import WikiPhysics.Basic

/-!
# Geophysical survey (archaeology)

Checks for the Hebrew article "סקר גאופיזי (ארכאולוגיה)":

* point current source on a uniform half-space: `V(r) = ρ I / (2π r)`; for the Wenner array
  (spacing `a`) the measured voltage is `ρ I / (2π a)`, so `ρ_a = 2π a V / I`; the example
  `a = 1 m`, `I = 1 mA`, `V = 16 mV` gives ≈ 100 Ω m;
* a gradiometer cancels any regional field that is the same at both sensors; dipole field on the
  axis `2 · 10⁻⁷ m / r³` T: 200 nT at 1 m for `m = 1 A m²`, 0.4 % of the Earth's 50 000 nT;
* proton-precession magnetometer `f = (γ_p/2π) B`: 2128.8–2128.9 Hz at 50 µT, from the
  CODATA proton gyromagnetic ratio (an axiom with an error bar);
* GPR: `v = c/√ε_r` (≈ 0.1 m/ns for `ε_r = 9`), depth `= v t / 2`, attenuation
  `α = σ Z₀ / (2√ε_r)`: wet clay (0.1 S/m, `ε_r = 25`) 0.27 m, dry sand (10⁻⁴ S/m, `ε_r = 4`) 106 m;
* EM38 low-induction-number conductivity `σ_a = 4 (H_s/H_p) / (ω μ₀ s²)`;
* readings on a 0.5 m × 0.125 m grid: 16 per m², 160 000 per hectare.
-/

namespace WikiPhysics.GeophysicalSurvey

open WikiPhysics

/-! ## Resistance survey -/

/-- Potential of a point electrode on a half-space of resistivity `ρ`. -/
noncomputable def pot (ρ I r : ℝ) : ℝ := ρ * I / (2 * Real.pi * r)

/-- Wenner array C1–P1–P2–C2 with spacing `a`: `V(P1) − V(P2) = ρ I / (2π a)`. -/
theorem wenner (ρ I a : ℝ) (ha : a ≠ 0) :
    (pot ρ I a - pot ρ I (2 * a)) - (pot ρ I (2 * a) - pot ρ I a) = ρ * I / (2 * Real.pi * a) := by
  have hp := Real.pi_pos.ne'
  unfold pot
  field_simp
  ring

/-- Inverting: `ρ = 2π a V / I`. -/
theorem wenner_rho (ρ I a V : ℝ) (ha : a ≠ 0) (hI : I ≠ 0) (hV : V = ρ * I / (2 * Real.pi * a)) :
    ρ = 2 * Real.pi * a * V / I := by
  have hp := Real.pi_pos.ne'
  rw [hV]
  field_simp

/-- `a = 1 m`, `I = 1 mA`, `V = 16 mV`: `ρ_a = 2π · 16` between 100.5 and 100.6 Ω m. -/
theorem wenner_example : 100.5 < 2 * Real.pi * 1 * 0.016 / 0.001 ∧ 2 * Real.pi * 1 * 0.016 / 0.001 < 100.6 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  rw [show (2 * Real.pi * 1 * 0.016 / 0.001 : ℝ) = 32 * Real.pi by ring]
  constructor <;> linarith

/-! ## Magnetometry -/

/-- A regional field `R` that is the same at both sensors cancels in the gradiometer. -/
theorem gradiometer_cancels (A1 A2 R : ℝ) : (A1 + R) - (A2 + R) = A1 - A2 := by ring

/-- On-axis dipole field `2 · 10⁻⁷ m / r³` (T): `m = 1 A m²` at 1 m gives 200 nT, 0.4 % of
50 000 nT. -/
theorem hearth_anomaly : (2e-7 : ℝ) * 1 / 1 ^ 3 * 1e9 = 200 ∧ (200 : ℝ) / 50000 = 0.004 := by norm_num

/-- Proton gyromagnetic ratio over 2π, MHz/T. -/
axiom gp : ℝ
/-- CODATA 2022: γ_p/2π = 42.577 478 461(18) MHz/T. -/
axiom gp_bar : (pm 42.577478461 0.000000018).mem gp

/-- Proton precession frequency in the Earth's field of 50 µT, Hz. -/
theorem precession_50uT : 2128.8 < gp * 1e6 * 5e-5 ∧ gp * 1e6 * 5e-5 < 2128.9 := by
  obtain ⟨h1, h2⟩ := gp_bar
  norm_num at h1 h2
  constructor <;> nlinarith

/-! ## Ground-penetrating radar -/

/-- `v = c/√9 = c/3`, just under 0.1 m/ns. -/
theorem gpr_speed : 0.0999e9 < c / 3 ∧ c / 3 < 0.1e9 := by unfold c; norm_num

/-- Depth from two-way time: 16 ns at 0.1 m/ns is 0.8 m. -/
theorem gpr_depth : (0.1 : ℝ) * 16 / 2 = 0.8 := by norm_num

/-- Attenuation `α = σ Z₀/(2√ε_r)` (Z₀ ≈ 376.73 Ω): 1/e depths `1/α`. -/
theorem gpr_attenuation :
    (0.26 : ℝ) < 1 / (0.1 * 376.73 / (2 * 5)) ∧ (1 : ℝ) / (0.1 * 376.73 / (2 * 5)) < 0.27 ∧
    (106 : ℝ) < 1 / (1e-4 * 376.73 / (2 * 2)) ∧ (1 : ℝ) / (1e-4 * 376.73 / (2 * 2)) < 107 := by norm_num

/-! ## EM conductivity -/

/-- EM38: `s = 1 m`, `f = 14.6 kHz`, `μ₀ ≈ 1.25664 × 10⁻⁶`: `4/(ω μ₀ s²)` is 34–35 S/m per unit
ratio, so `H_s/H_p = 10⁻³` means ≈ 0.035 S/m (≈ 29 Ω m). -/
theorem em38 : (34 : ℝ) < 4 / (2 * 3.1416 * 14600 * 1.25664e-6) ∧
    (4 : ℝ) / (2 * 3.1416 * 14600 * 1.25664e-6) < 35 := by norm_num

/-! ## Sampling -/

theorem readings_per_hectare : (1 : ℝ) / (0.5 * 0.125) = 16 ∧ (16 : ℝ) * 10000 = 160000 := by norm_num

end WikiPhysics.GeophysicalSurvey
