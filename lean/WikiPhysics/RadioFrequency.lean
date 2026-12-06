import WikiPhysics.Basic

/-!
# Radio frequency (תדר רדיו)

* **Wavelengths** λ = c/f: 1 MHz → between 299 and 300 m; 100 MHz → between 2.99 and 3.00 m; 2.4 GHz → between 0.124 and 0.125 m.
* **Skin depth** δ = √(2ρ/(ωμ₀)) in copper (ρ = 1.68·10⁻⁸ Ω·m): δ² at 1 MHz between (65.2 µm)² and (65.3 µm)²;
  at 1 GHz between (2.06 µm)² and (2.07 µm)². (Stated for δ², avoiding square roots; μ₀ = 4π·10⁻⁷.)
* **Reactances.** A 1 nF capacitor: 1/(2πf C) between 3.18 and 3.19 MΩ at 50 Hz, between 1.59 and 1.60 Ω at 100 MHz.
  A 100 nH wire: 2πfL between 62.8 and 62.9 Ω at 100 MHz.
* **Mismatch.** 75 Ω load on a 50 Ω line: Γ = 1/5, reflected power 4 %, VSWR = 3/2.
* **Short dipole** R_rad = 80π²(l/λ)²: a 1 km line at 50 Hz (λ = 6000 km) is below 2.2·10⁻⁵ Ω.
-/

namespace WikiPhysics.RadioFrequency

theorem wavelengths :
    (299 : ℝ) < c / 1e6 ∧ c / 1e6 < (300 : ℝ) ∧ (2.99 : ℝ) < c / 1e8 ∧ c / 1e8 < (3.00 : ℝ) ∧
    (0.124 : ℝ) < c / 2.4e9 ∧ c / 2.4e9 < (0.125 : ℝ) := by
  unfold c; refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma pi_bounds : (3.141592 : ℝ) < Real.pi ∧ Real.pi < 3.141593 := ⟨Real.pi_gt_d6, Real.pi_lt_d6⟩

/-- δ² = 2ρ/(2πf · 4π·10⁻⁷) = ρ/(4π² f 10⁻⁷). -/
theorem skin_1MHz : (65.2e-6 : ℝ) ^ 2 < 2 * 1.68e-8 / (2 * Real.pi * 1e6 * (4e-7 * Real.pi)) ∧
    2 * 1.68e-8 / (2 * Real.pi * 1e6 * (4e-7 * Real.pi)) < (65.3e-6 : ℝ) ^ 2 := by
  obtain ⟨p1, p2⟩ := pi_bounds
  have hp : (0 : ℝ) < 2 * Real.pi * 1e6 * (4e-7 * Real.pi) := by positivity
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

theorem skin_1GHz : (2.06e-6 : ℝ) ^ 2 < 2 * 1.68e-8 / (2 * Real.pi * 1e9 * (4e-7 * Real.pi)) ∧
    2 * 1.68e-8 / (2 * Real.pi * 1e9 * (4e-7 * Real.pi)) < (2.07e-6 : ℝ) ^ 2 := by
  obtain ⟨p1, p2⟩ := pi_bounds
  have hp : (0 : ℝ) < 2 * Real.pi * 1e9 * (4e-7 * Real.pi) := by positivity
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

theorem capacitor_50Hz : (3.18e6 : ℝ) < 1 / (2 * Real.pi * 50 * 1e-9) ∧ 1 / (2 * Real.pi * 50 * 1e-9) < (3.19e6 : ℝ) := by
  obtain ⟨p1, p2⟩ := pi_bounds
  have hp : (0 : ℝ) < 2 * Real.pi * 50 * 1e-9 := by positivity
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

theorem capacitor_100MHz : (1.59 : ℝ) < 1 / (2 * Real.pi * 1e8 * 1e-9) ∧ 1 / (2 * Real.pi * 1e8 * 1e-9) < (1.60 : ℝ) := by
  obtain ⟨p1, p2⟩ := pi_bounds
  have hp : (0 : ℝ) < 2 * Real.pi * 1e8 * 1e-9 := by positivity
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

theorem inductor_100MHz : (62.8 : ℝ) < 2 * Real.pi * 1e8 * 1e-7 ∧ 2 * Real.pi * 1e8 * 1e-7 < (62.9 : ℝ) := by
  obtain ⟨p1, p2⟩ := pi_bounds
  constructor <;> nlinarith

theorem mismatch : ((75 : ℝ) - 50) / (75 + 50) = 1 / 5 ∧ ((1 : ℝ) / 5) ^ 2 = 0.04 ∧ (1 + (1 : ℝ) / 5) / (1 - 1 / 5) = 3 / 2 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

theorem power_line_dipole : 80 * Real.pi ^ 2 * ((1e3 : ℝ) / 6e6) ^ 2 < (2.2e-5 : ℝ) := by
  obtain ⟨p1, p2⟩ := pi_bounds
  have : Real.pi ^ 2 < 9.87 := by nlinarith
  nlinarith

end WikiPhysics.RadioFrequency
