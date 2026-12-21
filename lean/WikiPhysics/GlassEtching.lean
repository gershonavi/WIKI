import WikiPhysics.Basic

/-!
# Glass etching — silicon, hydrofluoric acid, and the haze of a rough surface

* Experimental axiom: the standard atomic weight of silicon, given by IUPAC/CIAAW as the
  interval [28.084, 28.086] (natural variation of isotopic composition in normal materials).
* Within: the weighted mean of the nuclide masses (AME) with IUPAC's representative isotopic
  abundances, 27.976926535 × 0.92223 + 28.976494665 × 0.04685 + 29.973770136 × 0.03092
  = 28.0855 — a genuine computation from independent mass-spectrometric data.
* Excluded: isotopically pure ²⁸Si (27.977, the silicon of the Avogadro-project spheres),
  aluminium (26.982) and phosphorus (30.974).
* Calculations: the representative abundances sum to 1; HF needed per gram of SiO₂ for
  SiO₂ + 6 HF → H₂SiF₆ + 2 H₂O (1.99–2.00 g) and for SiO₂ + 4 HF → SiF₄ + 2 H₂O
  (1.33–1.34 g); the diffuse transmission (2πσ(n−1)/λ)² of a surface with σ = 10 nm
  (0.32–0.33 %) and σ = 1 nm (3.2–3.3 × 10⁻⁵).
-/

namespace WikiPhysics.GlassEtching

def siBar : Bar := ⟨28.084, 28.086⟩

axiom arSi : ℝ
axiom ciaaw_interval : siBar.mem arSi

theorem isotopic_mean_within_error_bar :
    siBar.mem (27.976926535 * 0.92223 + 28.976494665 * 0.04685 + 29.973770136 * 0.03092) := by
  unfold siBar; constructor <;> norm_num

theorem pure_si28_excluded : ¬ siBar.mem (27.976926535 : ℝ) := by
  unfold siBar; rintro ⟨h, _⟩; norm_num at h

theorem aluminium_excluded : ¬ siBar.mem (26.982 : ℝ) := by
  unfold siBar; rintro ⟨h, _⟩; norm_num at h

theorem phosphorus_excluded : ¬ siBar.mem (30.974 : ℝ) := by
  unfold siBar; rintro ⟨_, h⟩; norm_num at h

theorem abundances_sum : (0.92223 : ℝ) + 0.04685 + 0.03092 = 1 := by norm_num

/-- grams of HF per gram of SiO₂ (M_SiO₂ = 28.085 + 2·15.999, M_HF = 1.008 + 18.998). -/
theorem hf_to_hexafluorosilicic :
    (1.99 : ℝ) < 6 * (1.008 + 18.998) / (28.085 + 2 * 15.999) ∧
      6 * (1.008 + 18.998) / (28.085 + 2 * 15.999) < (2.00 : ℝ) := by
  constructor <;> norm_num

theorem hf_to_tetrafluoride :
    (1.33 : ℝ) < 4 * (1.008 + 18.998) / (28.085 + 2 * 15.999) ∧
      4 * (1.008 + 18.998) / (28.085 + 2 * 15.999) < (1.34 : ℝ) := by
  constructor <;> norm_num

lemma pi_sq_bounds : (9.8690 : ℝ) < Real.pi ^ 2 ∧ Real.pi ^ 2 < 9.8697 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  constructor <;> nlinarith

/-- Diffuse transmission fraction (2πσ(n−1)/λ)², n = 1.5, λ = 550 nm, σ = 10 nm: (π/55)². -/
theorem haze_10nm :
    0.0032 < (2 * Real.pi * 10e-9 * 0.5 / 550e-9) ^ 2 ∧ (2 * Real.pi * 10e-9 * 0.5 / 550e-9) ^ 2 < 0.0033 := by
  have e : (2 * Real.pi * 10e-9 * 0.5 / 550e-9) ^ 2 = Real.pi ^ 2 / 3025 := by ring
  rw [e]
  obtain ⟨h1, h2⟩ := pi_sq_bounds
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith

/-- σ = 1 nm: (π/550)². -/
theorem haze_1nm :
    3.2e-5 < (2 * Real.pi * 1e-9 * 0.5 / 550e-9) ^ 2 ∧ (2 * Real.pi * 1e-9 * 0.5 / 550e-9) ^ 2 < 3.3e-5 := by
  have e : (2 * Real.pi * 1e-9 * 0.5 / 550e-9) ^ 2 = Real.pi ^ 2 / 302500 := by ring
  rw [e]
  obtain ⟨h1, h2⟩ := pi_sq_bounds
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith

end WikiPhysics.GlassEtching
