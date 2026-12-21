import WikiPhysics.Basic

/-!
# Glass fiber — boron, drawing a filament, and why thin fibers are strong

* Experimental axiom: the standard atomic weight of boron, given by IUPAC/CIAAW as the
  interval [10.806, 10.821] (natural variation of the ¹⁰B/¹¹B ratio). E-glass is the largest
  single consumer of boron minerals.
* Within: the isotopic mean with representative abundances, 10.012936862 × 0.199 +
  11.009305167 × 0.801 = 10.811 — a computation from independent mass and abundance data.
* Excluded: pure ¹⁰B (10.013), pure ¹¹B (11.009) and carbon (12.011).
* Calculations: filament diameter from mass conservation, d = √(4ṁ/(πρv)), for 0.5 g/min per
  nozzle, ρ = 2580 kg/m³, v = 1 km/min (15.7–15.8 μm, via bounds on d²); the Griffith flaw
  size (K/(1.12σ))²/π at σ = 3445 MPa (12 nm, with π bounds); the elongation at break σ/E
  (4.53 %); specific stiffness of E-glass and S-2 glass; the rule-of-mixtures modulus of a
  60 % fiber composite (47 GPa); boron mass fraction of a glass with 7 % B₂O₃ (2.17 %).
-/

namespace WikiPhysics.GlassFiber

def boronBar : Bar := ⟨10.806, 10.821⟩

axiom arB : ℝ
axiom ciaaw_boron : boronBar.mem arB

theorem isotopic_mean_within_error_bar :
    boronBar.mem (10.012936862 * 0.199 + 11.009305167 * 0.801) := by
  unfold boronBar; constructor <;> norm_num

theorem pure_b10_excluded : ¬ boronBar.mem (10.012936862 : ℝ) := by
  unfold boronBar; rintro ⟨h, _⟩; norm_num at h

theorem pure_b11_excluded : ¬ boronBar.mem (11.009305167 : ℝ) := by
  unfold boronBar; rintro ⟨_, h⟩; norm_num at h

theorem carbon_excluded : ¬ boronBar.mem (12.011 : ℝ) := by
  unfold boronBar; rintro ⟨_, h⟩; norm_num at h

/-- d² = 4ṁ/(πρv) in m², ṁ = 0.5 g/min, v = 1000 m/min; d ∈ (15.7, 15.8) μm. -/
theorem filament_diameter_squared :
    (15.7e-6 : ℝ) ^ 2 < 4 * 0.5e-3 / (Real.pi * 2580 * 1000) ∧
      4 * 0.5e-3 / (Real.pi * 2580 * 1000) < (15.8e-6 : ℝ) ^ 2 := by
  have p1 := Real.pi_gt_d2
  have p2 := Real.pi_lt_d2
  have hp : 0 < Real.pi * 2580 * 1000 := by positivity
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

/-- Griffith critical flaw (m): (0.75/(1.12·3445))²/π. -/
theorem griffith_flaw :
    1.1e-8 < (0.75 / (1.12 * 3445)) ^ 2 / Real.pi ∧ (0.75 / (1.12 * 3445)) ^ 2 / Real.pi < 1.3e-8 := by
  have p1 := Real.pi_gt_d2
  have p2 := Real.pi_lt_d2
  have hp : 0 < Real.pi := Real.pi_pos
  constructor
  · rw [lt_div_iff₀ hp]; norm_num; nlinarith
  · rw [div_lt_iff₀ hp]; norm_num; nlinarith

theorem elongation_at_break : (0.0453 : ℝ) < 3445 / 76000 ∧ (3445 : ℝ) / 76000 < 0.0454 := by
  constructor <;> norm_num

theorem specific_stiffness :
    (29.4 : ℝ) < 76 / 2.58 ∧ (76 : ℝ) / 2.58 < 29.5 ∧ (34.7 : ℝ) < 85.5 / 2.46 ∧ (85.5 : ℝ) / 2.46 < 34.8 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem rule_of_mixtures : (0.6 : ℝ) * 76 + 0.4 * 3.5 = 47 := by norm_num

theorem boron_fraction :
    (0.0217 : ℝ) < 0.07 * (2 * 10.81) / (2 * 10.81 + 3 * 15.999) ∧
      (0.07 : ℝ) * (2 * 10.81) / (2 * 10.81 + 3 * 15.999) < 0.0218 := by
  constructor <;> norm_num

end WikiPhysics.GlassFiber
