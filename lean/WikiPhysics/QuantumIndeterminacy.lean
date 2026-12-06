import WikiPhysics.Basic

/-!
# Quantum indeterminacy (אי-קביעות קוונטית)

* **Spin-½ at an angle.** For a state polarised along z, a measurement along a direction at 60° gives +1 with
  probability cos²(30°) = 3/4.
* **Robertson for spin.** Δσ_x Δσ_y ≥ |⟨σ_z⟩|; for |↑⟩ both sides equal 1.
* **Electron in 1 Å.** Δv ≥ ħ/(2 m_e Δx) is between 5.78·10⁵ and 5.79·10⁵ m/s.
* **Experimental axiom.** Aspect, Grangier, Roger (1982): S = 2.697 ± 0.015.
  The local (deterministic hidden-variable) bound 2 is excluded; quantum mechanics with the experiment's visibility
  factor V = 0.9535 (2√2·V) lies inside, whereas the ideal 2√2 lies outside.
-/

namespace WikiPhysics.QuantumIndeterminacy

theorem spin_60deg : Real.cos (Real.pi / 6) ^ 2 = 3 / 4 := by
  rw [Real.cos_pi_div_six, div_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-- For |↑⟩: ⟨σx⟩ = ⟨σy⟩ = 0, ⟨σx²⟩ = ⟨σy²⟩ = 1, ⟨σz⟩ = 1, so Δσx·Δσy = 1 = |⟨σz⟩|. -/
theorem robertson_spin_up : Real.sqrt (1 - 0 ^ 2) * Real.sqrt (1 - 0 ^ 2) = |(1 : ℝ)| := by
  norm_num

theorem electron_1A : (5.78e5 : ℝ) < 1.0545718e-34 / (2 * 9.1093837e-31 * 1e-10) ∧
    1.0545718e-34 / (2 * 9.1093837e-31 * 1e-10) < (5.79e5 : ℝ) := by
  constructor <;> norm_num

/-- Aspect, Grangier, Roger, PRL 49 (1982) 91. -/
axiom S : ℝ
axiom S_measured : (pm 2.697 0.015).mem S

theorem local_bound_excluded : ¬ (pm 2.697 0.015).mem 2 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

lemma sqrt2_bounds : (1.41421 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 1.41422 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem quantum_with_visibility_within_error_bar : (pm 2.697 0.015).mem (2 * Real.sqrt 2 * 0.9535) := by
  obtain ⟨a, b⟩ := sqrt2_bounds
  constructor
  · show (2.697 : ℝ) - 0.015 ≤ 2 * Real.sqrt 2 * 0.9535; nlinarith
  · show 2 * Real.sqrt 2 * 0.9535 ≤ (2.697 : ℝ) + 0.015; nlinarith

theorem ideal_quantum_outside : ¬ (pm 2.697 0.015).mem (2 * Real.sqrt 2) := by
  obtain ⟨a, _⟩ := sqrt2_bounds
  rintro ⟨_, h2⟩
  have : 2 * Real.sqrt 2 ≤ (2.697 : ℝ) + 0.015 := h2
  linarith

theorem S_beats_local : (2 : ℝ) < S := by
  have : (2.697 : ℝ) - 0.015 ≤ S := S_measured.1
  linarith

end WikiPhysics.QuantumIndeterminacy
