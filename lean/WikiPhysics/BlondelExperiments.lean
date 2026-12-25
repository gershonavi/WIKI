import WikiPhysics.Basic

/-!
# Blondel's experiments (הניסויים של בלונדל)

**No experimental axiom.**  Blondel (Comptes rendus 159, 674–679, 1914)
reported the outcomes qualitatively (galvanometer deflection or none), and no
measured emf values are available to us, so no `*_within_error_bar` theorem
can be stated honestly.  The file checks the theory used in the article:

* the motional emf of a radial conductor rotating in a uniform field,
  `∫₀ᴿ ω r B dr = ½ B ω R²`, equals the flux-rule value `B π R² n`
  (`ω = 2πn`): experiments 1 and 4 agree with the flux rule;
* a contact at radius `a` gives `½ B ω a²`, proportional to the enclosed
  area (experiment 4);
* a wire moving along itself feels no motional emf, `(v × B)·v = 0`
  (experiments 2 and 3, where the flux rule fails);
* the swept-flux identity `B·(v × dl) = −(v × B)·dl`, which is the step
  that makes the flux rule valid for *material* circuits;
* the worked example `B = 0.05 T`, `R = 0.1 m`, `n = 10 s⁻¹`:
  emf ∈ (15.7, 15.8) mV.
-/

namespace WikiPhysics.BlondelExperiments

/-- Motional emf of a radial segment from the axis to radius `a`. -/
theorem radial_emf (B ω a : ℝ) :
    ∫ r in (0:ℝ)..a, ω * r * B = B * ω * a ^ 2 / 2 := by
  have : (fun r : ℝ => ω * r * B) = fun r => (ω * B) * r := by funext r; ring
  rw [this, intervalIntegral.integral_const_mul, integral_id]
  ring

/-- With `ω = 2πn` it equals the flux-rule value `Φ n = B π R² n`. -/
theorem radial_equals_flux_rule (B n R : ℝ) :
    B * (2 * Real.pi * n) * R ^ 2 / 2 = (B * Real.pi * R ^ 2) * n := by ring

/-- Experiment 4: the emf for a contact at radius `a` is `(a/R)²` of the full value. -/
theorem area_proportional (B ω a R : ℝ) (hR : R ≠ 0) (hB : B ≠ 0) (hω : ω ≠ 0) :
    (B * ω * a ^ 2 / 2) / (B * ω * R ^ 2 / 2) = (Real.pi * a ^ 2) / (Real.pi * R ^ 2) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- Cross product in components. -/
def cross (u w : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (u.2.1 * w.2.2 - u.2.2 * w.2.1, u.2.2 * w.1 - u.1 * w.2.2, u.1 * w.2.1 - u.2.1 * w.1)
def dot (u w : ℝ × ℝ × ℝ) : ℝ := u.1 * w.1 + u.2.1 * w.2.1 + u.2.2 * w.2.2

/-- A conductor element moving along itself (`dl ∥ v`) gets no motional emf. -/
theorem along_itself (v B : ℝ × ℝ × ℝ) (c : ℝ) :
    dot (cross v B) (c • v) = 0 := by
  obtain ⟨v1, v2, v3⟩ := v; obtain ⟨b1, b2, b3⟩ := B
  simp [cross, dot]; ring

/-- Swept flux: `B · (v × dl) = −(v × B) · dl`. -/
theorem swept_flux (v B dl : ℝ × ℝ × ℝ) :
    dot B (cross v dl) = - dot (cross v B) dl := by
  obtain ⟨v1, v2, v3⟩ := v; obtain ⟨b1, b2, b3⟩ := B; obtain ⟨l1, l2, l3⟩ := dl
  simp [cross, dot]; ring

/-- Worked example: `B = 0.05 T`, `R = 0.1 m`, `n = 10 s⁻¹` gives 15.7–15.8 mV. -/
theorem example_emf :
    (0.0157:ℝ) < (0.05 * Real.pi * 0.1 ^ 2) * 10 ∧ (0.05 * Real.pi * 0.1 ^ 2) * 10 < 0.0158 := by
  have h1 := Real.pi_gt_d2
  have h2 := Real.pi_lt_d2
  constructor <;> nlinarith

end WikiPhysics.BlondelExperiments
