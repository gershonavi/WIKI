import WikiPhysics.Basic

/-!
# Archaeoacoustics — chirped staircase echo and Helmholtz resonance of acoustic jars

* Experimental axiom: speed of sound in dry air at 20 °C, c = 343.2 ± 0.1 m/s (handbook value;
  the bar is ours).
* Propagated: for a staircase with tread 0.263 m and riser 0.262 m (≈ El Castillo, Chichén Itzá),
  the pitch of echoes from the lowest steps tends to c/(2·tread) ∈ [652.2, 652.7] Hz and from far
  steps to c/(2·diagonal); a jar with neck radius 3 cm, length 5 cm (+ end correction 1.7 r) and
  volume 20 L has (c/2π)√(A/(V L')) — here only f² is bounded. Propagation only: the chirp model
  is a simplification of the diffraction-grating analysis.
* Algebra: successive-step path difference for a far listener and the Helmholtz formula.
-/

namespace WikiPhysics.Archaeoacoustics

def soundSpeed : Bar := ⟨343.2 - 0.1, 343.2 + 0.1⟩

axiom cAir : ℝ
axiom cAir_measured : soundSpeed.mem cAir

theorem near_step_pitch (c : ℝ) (hc : soundSpeed.mem c) :
    (652.2 : ℝ) ≤ c / (2 * 0.263) ∧ c / (2 * 0.263) ≤ (652.7 : ℝ) := by
  obtain ⟨h1, h2⟩ := hc
  have h1' : (343.2 - 0.1 : ℝ) ≤ c := h1
  have h2' : c ≤ (343.2 + 0.1 : ℝ) := h2
  constructor
  · rw [le_div_iff₀ (by norm_num)]; linarith
  · rw [div_le_iff₀ (by norm_num)]; linarith

/-- Step diagonal² = 0.263² + 0.262² = 0.137813; far-step pitch c/(2·diag): bound its square. -/
theorem far_step_pitch_sq (c : ℝ) (hc : soundSpeed.mem c) :
    (213500 : ℝ) ≤ c^2 / (4 * (0.263^2 + 0.262^2)) ∧ c^2 / (4 * (0.263^2 + 0.262^2)) ≤ (213800 : ℝ) := by
  obtain ⟨h1, h2⟩ := hc
  have h1' : (343.2 - 0.1 : ℝ) ≤ c := h1
  have h2' : c ≤ (343.2 + 0.1 : ℝ) := h2
  constructor
  · rw [le_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_le_iff₀ (by norm_num)]; nlinarith

/-- Helmholtz: f² = c² A /(4π² V L'); with A = π r²: f² = c² r² /(4π V L'). Worked:
r = 0.03, V = 0.02, L' = 0.05 + 1.7·0.03 = 0.101. -/
theorem helmholtz_form (c r V L : ℝ) (hV : V ≠ 0) (hL : L ≠ 0) (hpi : Real.pi ≠ 0) :
    c^2 * (Real.pi * r^2) / (4 * Real.pi^2 * V * L) = c^2 * r^2 / (4 * Real.pi * V * L) := by
  rw [show c^2 * (Real.pi * r^2) / (4 * Real.pi^2 * V * L)
      = (c^2 * r^2 / (4 * Real.pi * V * L)) * (Real.pi / Real.pi) by ring, div_self hpi, mul_one]

theorem helmholtz_worked :
    (4170 : ℝ) ≤ 343.2^2 * 0.03^2 / (4 * 3.1416 * 0.02 * (0.05 + 1.7 * 0.03)) ∧
    343.2^2 * 0.03^2 / (4 * 3.1415 * 0.02 * (0.05 + 1.7 * 0.03)) ≤ (4180 : ℝ) := by
  constructor <;> norm_num

end WikiPhysics.Archaeoacoustics
