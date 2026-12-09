import WikiPhysics.Basic

/-!
# Sisir Kumar Sarkar — laser isotope selection in SF₆

* Experimental bar: the Q branch of the ν₃ band of ³²SF₆ spans 947.6–948.3 cm⁻¹
  (diode-laser analysis of ≈ 3000 transitions; "Diode laser spectroscopy of SF₆: an update",
  Ohio State Symposium on Molecular Spectroscopy). This is the measured extent of the band, used as the bar.
* Theory: the CO₂ laser P(16) line of the 10.4 μm band from the CO₂ constants,
  ν = ν₀ − (B′ + B″)J + (B′ − B″)J², ν₀ = 960.959, B′ = 0.387141, B″ = 0.390188 → 947.742 cm⁻¹ — inside.
* Excluded: the neighbouring lines P(14), P(18) and P(22) (942.383 cm⁻¹, which reaches only P(84)), and the
  stretch-only prediction for ³⁴SF₆.
* Worked numbers: the Wilson-G ratio for ³³SF₆ and ³⁴SF₆, the photon energy and photon count.
-/

namespace WikiPhysics.SisirKumarSarkar

axiom nuQ : ℝ
axiom nuQ_measured : (Bar.mk 947.6 948.3).mem nuQ

def pLine (J : ℝ) : ℝ := 960.959 - (0.387141 + 0.390188) * J + (0.387141 - 0.390188) * J ^ 2

theorem p16_value : pLine 16 = 947.741704 := by unfold pLine; norm_num

theorem p16_within_error_bar : (Bar.mk 947.6 948.3).mem (pLine 16) := by
  unfold pLine; constructor <;> norm_num

theorem p14_excluded : ¬ (Bar.mk 947.6 948.3).mem (pLine 14) := by
  unfold pLine; rintro ⟨_, h⟩; norm_num at h

theorem p18_excluded : ¬ (Bar.mk 947.6 948.3).mem (pLine 18) := by
  unfold pLine; rintro ⟨h, _⟩; norm_num at h

theorem p22_value : pLine 22 = 942.383014 := by unfold pLine; norm_num

/-- Stretch-only G-matrix ratio squared, (1/m_F + 2/m_A)/(1/m_F + 2/m₃₂). -/
noncomputable def ratioSq (mA : ℝ) : ℝ := (1 / 18.998403 + 2 / mA) / (1 / 18.998403 + 2 / 31.972071)

/-- ³³SF₆: 948.10 · √ratio between 940.2 and 940.3, i.e. ratio² between (940.2/948.1)² and (940.3/948.1)². -/
theorem s33_model : (940.2 / 948.10 : ℝ) ^ 2 < ratioSq 32.971459 ∧ ratioSq 32.971459 < (940.3 / 948.10 : ℝ) ^ 2 := by
  unfold ratioSq; constructor <;> norm_num

/-- The model shift for ³³S (< 7.9 cm⁻¹) misses the measured 939.01 (shift 9.09). -/
theorem s33_model_short : (939.02 / 948.10 : ℝ) ^ 2 < ratioSq 32.971459 := by
  unfold ratioSq; norm_num

/-- ³⁴SF₆ predicted near 932.85 cm⁻¹ — far outside the ³²SF₆ Q branch the P(16) line excites. -/
theorem s34_far : ratioSq 33.967867 < (933 / 948.10 : ℝ) ^ 2 := by unfold ratioSq; norm_num

/-- Photon energy 948 cm⁻¹ × 1.239842e-4 eV cm and ~34 photons for 4 eV. -/
theorem photons : (34 : ℝ) < 4 / (948 * 1.239842e-4) ∧ 4 / (948 * 1.239842e-4) < (34.1 : ℝ) := by
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

end WikiPhysics.SisirKumarSarkar
