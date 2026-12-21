import WikiPhysics.Basic

/-!
# Laminated glass — ply coupling, coincidence frequency, float-glass composition

* Experimental axiom: the certified CaO mass fraction of NIST SRM 1831 (soda-lime sheet
  glass, the material of the plies of ordinary laminated glass), 8.20 ± 0.05 %.
* Within (honest note: a closure check, not an independent analysis): 100 % minus all the
  other certified constituents of the same certificate gives 8.194 %.
* Excluded: zero, the certified MgO fraction (3.51 %), and 10 % CaO (typical container glass).
* Calculations: bending-effective thickness of a 2.5 + 0.38 + 2.5 mm laminate with no
  coupling (h³ = 31.25 mm³) and full coupling (h³ ≈ 155.7 mm³), and the stiffness ratio;
  the coincidence frequency of a 5 mm glass pane (≈ 2.39 kHz, with π bounds); interface
  reflectance between PVB (1.48) and glass (1.52); UV absorbance for 99.9 % blocking;
  pressure load on an airliner cockpit window.
-/

namespace WikiPhysics.LaminatedGlass

axiom caoSRM1831 : ℝ
axiom nist_srm1831_cao : (pm 8.20 0.05).mem caoSRM1831

theorem by_difference_within_error_bar :
    (pm 8.20 0.05).mem ((100 : ℝ) - (73.08 + 13.32 + 3.51 + 1.21 + 0.33 + 0.25 + 0.087 + 0.019)) := by
  unfold pm Bar.mem; constructor <;> norm_num

theorem zero_excluded : ¬ (pm 8.20 0.05).mem (0 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨h, _⟩; norm_num at h

theorem mgo_excluded : ¬ (pm 8.20 0.05).mem (3.51 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨h, _⟩; norm_num at h

theorem container_glass_excluded : ¬ (pm 8.20 0.05).mem (10 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨_, h⟩; norm_num at h

/-- Cubes of effective thickness (mm³): loose plies and full shear coupling. -/
theorem effective_thickness :
    (2.5 : ℝ) ^ 3 + 2.5 ^ 3 = 31.25 ∧
      (155.6 : ℝ) < 2.5 ^ 3 + 2.5 ^ 3 + 12 * (2.5 * 2.5 * (2.5 + 0.38) ^ 2 / 5) ∧
      (2.5 : ℝ) ^ 3 + 2.5 ^ 3 + 12 * (2.5 * 2.5 * (2.5 + 0.38) ^ 2 / 5) < 155.7 ∧
      (5.37 : ℝ) ^ 3 < 155.6 ∧ (155.7 : ℝ) < 5.39 ^ 3 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem stiffness_ratio : (4.97 : ℝ) < 155.6 / 31.25 ∧ (155.7 : ℝ) / 31.25 < 4.99 := by
  constructor <;> norm_num

/-- f_c² π² = c⁴ · 12 ρ (1 − ν²) / (E · 4 h²); f_c between 2380 and 2400 Hz. -/
theorem coincidence_frequency :
    (2380 : ℝ) ^ 2 * Real.pi ^ 2 < 343 ^ 4 * (12 * 2500 * (1 - 0.22 ^ 2) / 70e9) / (4 * 0.005 ^ 2) ∧
      (343 : ℝ) ^ 4 * (12 * 2500 * (1 - 0.22 ^ 2) / 70e9) / (4 * 0.005 ^ 2) < 2400 ^ 2 * Real.pi ^ 2 := by
  have p1 := Real.pi_gt_d2
  have p2 := Real.pi_lt_d2
  have hp : 0 < Real.pi := Real.pi_pos
  have s1 : Real.pi ^ 2 < 9.9225 := by nlinarith
  have s2 : 9.8596 < Real.pi ^ 2 := by nlinarith
  constructor
  · have : (2380 : ℝ) ^ 2 * Real.pi ^ 2 < 2380 ^ 2 * 9.9225 := by nlinarith
    linarith [show (2380 : ℝ) ^ 2 * 9.9225 < 343 ^ 4 * (12 * 2500 * (1 - 0.22 ^ 2) / 70e9) / (4 * 0.005 ^ 2) by norm_num]
  · have : (2400 : ℝ) ^ 2 * 9.8596 < 2400 ^ 2 * Real.pi ^ 2 := by nlinarith
    linarith [show (343 : ℝ) ^ 4 * (12 * 2500 * (1 - 0.22 ^ 2) / 70e9) / (4 * 0.005 ^ 2) < 2400 ^ 2 * 9.8596 by norm_num]

theorem interface_reflectance :
    (1.77e-4 : ℝ) < ((1.52 - 1.48) / (1.52 + 1.48)) ^ 2 ∧ (((1.52 : ℝ) - 1.48) / (1.52 + 1.48)) ^ 2 < 1.78e-4 := by
  constructor <;> norm_num

/-- 99.9 % blocked means transmittance 10⁻³, absorbance 3. -/
theorem uv_absorbance : (1 : ℝ) - 0.999 = 10 ^ (-(3 : ℤ)) := by norm_num

/-- Cockpit window 0.5 m × 0.4 m at 59.3 kPa: total force (N). -/
theorem window_load : (59.3e3 : ℝ) * 0.5 * 0.4 = 11860 := by norm_num

end WikiPhysics.LaminatedGlass
