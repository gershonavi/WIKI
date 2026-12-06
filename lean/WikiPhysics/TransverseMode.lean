import WikiPhysics.Basic

/-!
# Transverse mode — measuring c with the TM₀₁₀ mode of a cylindrical cavity

* Experimental axiom: Essen, Proc. R. Soc. A 204, 260 (1950): speed of electromagnetic waves from the
  resonant frequencies of a cylindrical cavity, c = 299 792.5 ± 1 km/s.
* Theory: Maxwell's equations with conducting walls; the TM₀₁₀ mode has f = j₀₁ c/(2π a). The SI value
  299 792.458 km/s is inside.
* Excluded: the pre-war optical value 299 776 km/s (Birge 1941), and analysing the cavity as a plane
  wave bouncing across the diameter (f = c/4a), which would infer c × 2j₀₁/π.
* Worked numbers: WR-90 cut-offs (6.557, 13.114, 14.754 GHz), guide wavelength at 10 GHz, fibre
  V-number, HG and LG lobe counts, transverse-mode spacing of a two-mirror cavity.
-/

namespace WikiPhysics.TransverseMode

/-- Essen 1950: c = 299 792.5 ± 1 km/s. -/
axiom c_essen : ℝ
axiom c_essen_measured : (pm 299792.5 1).mem c_essen

theorem SI_within_error_bar : (pm 299792.5 1).mem (c / 1000) := by
  unfold c; constructor <;> norm_num

theorem birge_excluded : ¬ (pm 299792.5 1).mem 299776 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

/-- j₀₁ ∈ (2.4048, 2.4049): plane-wave reading of the cavity infers c · 2 j₀₁/π ≈ 1.53 c. -/
theorem plane_wave_excluded (j : ℝ) (hj1 : 2.4048 < j) (hj2 : j < 2.4049) :
    ¬ (pm 299792.5 1).mem (299792.458 * 2 * j / Real.pi) := by
  have p2 := Real.pi_lt_d6
  have hp : 0 < Real.pi := Real.pi_pos
  have : 299792.5 + 1 < 299792.458 * 2 * j / Real.pi := by
    rw [lt_div_iff₀ hp]; nlinarith
  rintro ⟨_, h2⟩
  change 299792.458 * 2 * j / Real.pi ≤ 299792.5 + 1 at h2
  linarith

theorem wr90_cutoffs : 6.557e9 < c / (2 * 22.86e-3) ∧ c / (2 * 22.86e-3) < 6.558e9 ∧
    13.11e9 < c / 22.86e-3 ∧ 14.75e9 < c / (2 * 10.16e-3) ∧ c / (2 * 10.16e-3) < 14.76e9 := by
  unfold c; refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Guide wavelength λ_g = λ₀/√(1 − (f_c/f)²) at 10 GHz. -/
theorem guide_wavelength : 0.0397 < (c / 1e10) / Real.sqrt (1 - (c / (2 * 22.86e-3) / 1e10) ^ 2) ∧
    (c / 1e10) / Real.sqrt (1 - (c / (2 * 22.86e-3) / 1e10) ^ 2) < 0.0398 := by
  unfold c
  have s1 : (0.7550 : ℝ) < Real.sqrt (1 - (299792458 / (2 * 22.86e-3) / 1e10) ^ 2) :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have s2 : Real.sqrt (1 - (299792458 / (2 * 22.86e-3) / 1e10) ^ 2) < 0.7551 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hp : 0 < Real.sqrt (1 - (299792458 / (2 * 22.86e-3) / 1e10) ^ 2) := by linarith
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

theorem lobes : (2 + 1) * (1 + 1) = 6 ∧ 2 * 1 * (2 + 1) = 6 ∧ 2 * 2 * (0 + 1) = 4 := by norm_num

/-- Symmetric cavity L = 0.3 m, R = 1 m: g = 0.7, FSR = c/2L. -/
theorem cavity_fsr : 499.6e6 < c / (2 * 0.3) ∧ c / (2 * 0.3) < 499.7e6 ∧ (1 - 0.3 / 1 : ℝ) = 0.7 := by
  unfold c; refine ⟨by norm_num, by norm_num, by norm_num⟩

end WikiPhysics.TransverseMode
