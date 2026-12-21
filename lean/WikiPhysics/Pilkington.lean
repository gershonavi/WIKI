import WikiPhysics.Basic

/-!
# Pilkington — the float glass process

* Experimental axiom: the certified SiO₂ mass fraction of NIST SRM 1831 (soda-lime sheet glass,
  a float glass), 73.08 ± 0.08 %.
* Within (honest note: a closure check with the other certified constituents of the same
  certificate, not an independent analysis): 100 − (13.32 + 8.20 + 3.51 + 1.21 + 0.33 + 0.25 +
  0.087 + 0.019) = 73.074 %.
* Excluded: pure silica (100 %), 72 % and the certified Na₂O fraction (13.32 %).
* Calculations: equilibrium thickness of glass floating on tin,
  t² = 2Σγ·ρ_t / (g ρ_g (ρ_t − ρ_g)) with Σγ = 0.35 N/m (≈ 6.8 mm), its submerged part t·ρ_g/ρ_t
  (≈ 2.6 mm); sagitta of the Earth's curvature across a 4 m ribbon L²/(8R) (≈ 0.31 µm);
  line speed of a 600 t/day line making 4 mm glass 3.3 m wide (≈ 0.21 m/s).
-/

namespace WikiPhysics.Pilkington

axiom sio2SRM1831 : ℝ
axiom nist_srm1831_sio2 : (pm 73.08 0.08).mem sio2SRM1831

theorem by_difference_within_error_bar :
    (pm 73.08 0.08).mem ((100 : ℝ) - (13.32 + 8.20 + 3.51 + 1.21 + 0.33 + 0.25 + 0.087 + 0.019)) := by
  unfold pm Bar.mem; constructor <;> norm_num

theorem pure_silica_excluded : ¬ (pm 73.08 0.08).mem (100 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨_, h⟩; norm_num at h

theorem seventy_two_excluded : ¬ (pm 73.08 0.08).mem (72 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨h, _⟩; norm_num at h

theorem soda_excluded : ¬ (pm 73.08 0.08).mem (13.32 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨h, _⟩; norm_num at h

/-- t² for Σγ = 0.35 N/m, ρ_t = 6500, ρ_g = 2500, g = 9.81: between (6.80 mm)² and (6.82 mm)². -/
theorem float_thickness :
    (0.00680 : ℝ) ^ 2 < 2 * 0.35 * 6500 / (9.81 * 2500 * (6500 - 2500)) ∧
      (2 : ℝ) * 0.35 * 6500 / (9.81 * 2500 * (6500 - 2500)) < 0.00682 ^ 2 := by
  constructor <;> norm_num

/-- Submerged depth of a 6.81 mm sheet: 6.81·2500/6500 between 2.61 and 2.62 mm. -/
theorem submerged_depth : (2.61 : ℝ) < 6.81 * 2500 / 6500 ∧ (6.81 : ℝ) * 2500 / 6500 < 2.62 := by
  constructor <;> norm_num

/-- Sagitta of the Earth across 4 m: 16/(8·6.371 × 10⁶) between 0.31 and 0.32 µm. -/
theorem earth_sagitta : (0.31e-6 : ℝ) < 16 / (8 * 6.371e6) ∧ (16 : ℝ) / (8 * 6.371e6) < 0.32e-6 := by
  constructor <;> norm_num

/-- 600 t/day of 4 mm glass, 3.3 m wide: ribbon speed between 0.21 and 0.211 m/s. -/
theorem line_speed :
    (0.21 : ℝ) < 600e3 / (86400 * 2500 * 3.3 * 0.004) ∧ (600e3 : ℝ) / (86400 * 2500 * 3.3 * 0.004) < 0.211 := by
  constructor <;> norm_num

end WikiPhysics.Pilkington
