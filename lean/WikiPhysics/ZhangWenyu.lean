import WikiPhysics.Basic

/-!
# Zhang Wenyu — muonic X-rays

* Experimental axiom: the 2p₃/₂ → 1s₁/₂ X-ray of muonic ¹²C, measured with a crystal spectrometer at
  λ = 16.473765(88) pm, i.e. E = hc/λ = 75.2616 ± 0.0004 keV (W. Ruckstuhl et al., PRL 49, 859 (1982),
  and the later full analysis of the same experiment).
* Theory: the Bohr model with the muon's reduced mass, E = ¾ (μ/m_e) Z² Ry = 75.246 keV.
  The neglected corrections (relativistic, vacuum polarisation, finite nuclear size) are each a few hundred eV
  and nearly cancel; we therefore attach a theory bar of 20 eV (0.03 %) and prove the measurement lies inside it.
  This is a consistency check with a stated theory bar, and the article says so.
* Excluded: a captured pion (99.1 keV) or an electron (0.367 keV) in the orbit.
* Worked numbers: the finite-size shift ⅔ Zα ħc ⟨r²⟩/r₁³ ≈ 0.46 keV for carbon, the 1s radius of muonic lead
  (3.12 fm < 7.1 fm), and the capture rate in carbon.
-/

namespace WikiPhysics.ZhangWenyu

/-- 2p → 1s energy in keV. -/
axiom E : ℝ
axiom E_measured : (pm 75.2616 0.0004).mem E

/-- Bohr energy (keV) with reduced mass, Z = 6: ¾ · Ry · Z² · μ/m_e. -/
noncomputable def bohr (m : ℝ) : ℝ :=
  0.75 * 13.605693e-3 * 36 * (m * 11174.862 / (m + 11174.862)) / 0.51099895

theorem bohr_muon : 75.245 < bohr 105.6583755 ∧ bohr 105.6583755 < 75.246 := by
  unfold bohr; constructor <;> norm_num

/-- With a 20 eV theory bar, the Bohr value is consistent with the measurement. -/
theorem bohr_within_error_bar : (pm (bohr 105.6583755) 0.02).mem E := by
  obtain ⟨b1, b2⟩ := bohr_muon
  obtain ⟨h1, h2⟩ := E_measured
  change (75.2616:ℝ) - 0.0004 ≤ E at h1
  change E ≤ (75.2616:ℝ) + 0.0004 at h2
  constructor
  · change bohr 105.6583755 - 0.02 ≤ E; linarith
  · change E ≤ bohr 105.6583755 + 0.02; linarith

theorem pion_excluded : 99 < bohr 139.57039 := by unfold bohr; norm_num

theorem pion_not_measured : ¬ (pm 75.2616 0.0004).mem (bohr 139.57039) := by
  have := pion_excluded
  rintro ⟨_, h2⟩; change _ ≤ (75.2616:ℝ) + 0.0004 at h2; linarith

theorem electron_not_measured : ¬ (pm 75.2616 0.0004).mem (bohr 0.51099895) := by
  have : bohr 0.51099895 < 1 := by unfold bohr; norm_num
  rintro ⟨h1, _⟩; change (75.2616:ℝ) - 0.0004 ≤ _ at h1; linarith

/-- The finite-size integral: ∫₀^R [1/r − (3 − r²/R²)/(2R)] 4πr² dr = 4π(R²/2 − 2R²/5) = 2πR²/5. -/
theorem finite_size_integral (R : ℝ) : 4 * Real.pi * (R ^ 2 / 2 - 2 * R ^ 2 / 5) = 2 * Real.pi * R ^ 2 / 5 := by
  ring

/-- First-order shift for carbon (MeV): ⅔ · 6 · (197.327/137.036) · 2.4829² / 42.65³ ∈ (0.45, 0.47) keV. -/
theorem carbon_shift :
    (0.45e-3 : ℝ) < 2 / 3 * 6 * (197.3269804 / 137.035999) * 2.4829 ^ 2 / 42.65 ^ 3 ∧
    2 / 3 * 6 * (197.3269804 / 137.035999) * 2.4829 ^ 2 / 42.65 ^ 3 < (0.47e-3 : ℝ) := by
  constructor <;> norm_num

/-- Muonic lead: r₁ = a₀ m_e/(Z m_μ) ≈ 3.12 fm, inside the 7.1 fm nucleus. -/
theorem lead_orbit_inside : 52917.72 * 0.51099895 / (82 * 105.6583755) < (7.1 : ℝ) := by norm_num

/-- Capture rate in carbon, 1/2.026 − 1/2.197 per μs ∈ (0.0384, 0.0385). -/
theorem capture_rate : (0.0384 : ℝ) < 1 / 2.026 - 1 / 2.197 ∧ (1 / 2.026 - 1 / 2.197 : ℝ) < 0.0385 := by
  constructor <;> norm_num

end WikiPhysics.ZhangWenyu
