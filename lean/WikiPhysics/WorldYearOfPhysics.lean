import WikiPhysics.Basic

/-!
# World Year of Physics 2005 — the physics of 1905

* Experimental axiom: the direct test of E = mc² (Rainville et al., Nature 438, 1096, 2005):
  1 − Δm c²/(hν) = (−1.4 ± 4.4) × 10⁻⁷.
* Einstein's prediction (0) lies inside the bar; the pre-relativistic electromagnetic mass m = (4/3)E/c²
  (deviation −1/3) is excluded.
* Worked numbers: the photoelectric effect on sodium at 400 nm, the Stokes–Einstein diffusion coefficient
  of a 0.5 μm sphere in water, the GPS velocity time dilation per day, and the energy in one gram.
-/

namespace WikiPhysics.WorldYearOfPhysics

axiom deviation : ℝ
axiom deviation_measured : (pm (-1.4e-7) 4.4e-7).mem deviation

theorem einstein_within_error_bar : (pm (-1.4e-7) 4.4e-7).mem (0 : ℝ) := by
  constructor <;> norm_num

theorem electromagnetic_mass_excluded : ¬ (pm (-1.4e-7) 4.4e-7).mem (1 - 4 / 3 : ℝ) := by
  rintro ⟨h1, _⟩; norm_num at h1

/-- The measured ratio Δm c² / hν = 1 − deviation lies between 1 − 3.0·10⁻⁷ and 1 + 5.8·10⁻⁷. -/
theorem ratio_bounds : 1 - 3.0e-7 ≤ 1 - deviation ∧ 1 - deviation ≤ (1 + 5.8e-7 : ℝ) := by
  obtain ⟨h1, h2⟩ := deviation_measured
  change (-1.4e-7 : ℝ) - 4.4e-7 ≤ deviation at h1
  change deviation ≤ (-1.4e-7 : ℝ) + 4.4e-7 at h2
  constructor <;> linarith

/-- Photoelectric effect: 1239.84/400 − 2.28 eV is between 0.81 and 0.83 eV; the threshold is 543–545 nm. -/
theorem photoelectric : (0.81 : ℝ) < 1239.84 / 400 - 2.28 ∧ (1239.84 / 400 - 2.28 : ℝ) < 0.83 ∧
    (543 : ℝ) < 1239.84 / 2.28 ∧ (1239.84 / 2.28 : ℝ) < 545 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

noncomputable def diffusion : ℝ := 1.380649e-23 * 293.15 / (6 * Real.pi * 1.002e-3 * 0.5e-6)

/-- Stokes–Einstein: D is between 4.28 and 4.30 × 10⁻¹³ m²/s. -/
theorem stokes_einstein : 4.28e-13 < diffusion ∧ diffusion < 4.30e-13 := by
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  have hd : 0 < 6 * Real.pi * 1.002e-3 * 0.5e-6 := by positivity
  unfold diffusion
  constructor
  · rw [lt_div_iff₀ hd]; nlinarith
  · rw [div_lt_iff₀ hd]; nlinarith

/-- GPS: v²/(2c²) · 86400 s with v = 3874 m/s is between 7.2 and 7.3 μs. -/
theorem gps_velocity : (7.2e-6 : ℝ) < 3874 ^ 2 / (2 * 299792458 ^ 2) * 86400 ∧
    (3874 ^ 2 / (2 * 299792458 ^ 2) * 86400 : ℝ) < 7.3e-6 := by
  constructor <;> norm_num

/-- One gram: 10⁻³ c² J divided by 4.184·10¹² J/kt is between 21.4 and 21.5 kilotons. -/
theorem one_gram : (21.4 : ℝ) < 1e-3 * 299792458 ^ 2 / 4.184e12 ∧
    (1e-3 * 299792458 ^ 2 / 4.184e12 : ℝ) < 21.5 := by
  constructor <;> norm_num

end WikiPhysics.WorldYearOfPhysics
