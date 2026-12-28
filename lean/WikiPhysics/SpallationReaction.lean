import WikiPhysics.Basic

/-!
# Spallation (ספלציה)

Exact statements:
* `reflected`: the stress behind a free face for a triangular pulse is `σ₀ · 2x/l`, zero at the face; `spall_depth`;
* `sum_lead`: the energy bins of the measured lead multiplicity add up;
* worked numbers.

Experiment (axioms; Leray et al., arXiv nucl-ex/0112003, neutrons between 2 and 20 MeV per reaction, published errors):
* `pb800` 6.5 ± 0.7, `pb1600` 10.1 ± 1.0 (lead), `fe1200` 1.7 ± 0.2, `pb1200` 8.3 ± 0.8;
* `more_energy_outside_error_bar`: yield does **not** grow in proportion to the energy (doubling is excluded);
* `heavy_target`: lead gives more than three times the yield of iron.

Not checked: the evaporation estimate rests on rounded textbook values (level density A/8, 7 MeV binding);
production rate of beryllium-10 (about 4 per gram and year) is a rounded value from memory.
-/

namespace WikiPhysics.SpallationReaction

noncomputable section

/-- tension from the reflected front plus the part of the incoming pulse that lies `2x` behind it -/
theorem reflected (s l x : ℝ) : s + -(s * (1 - 2 * x / l)) = s * (2 * x / l) := by ring

theorem spall_depth (s l x st : ℝ) (hs : s ≠ 0) (hl : l ≠ 0) (h : s * (2 * x / l) = st) : x = l * st / (2 * s) := by
  rw [← h]; field_simp

theorem concrete : (40 * 3 / (2 * 20) : ℝ) = 3 := by norm_num

theorem sum_lead : (5.8 + 8.3 + 2.7 : ℝ) = 16.8 ∧ |(17.4 - 16.8 : ℝ)| < 0.8 := by
  constructor
  · norm_num
  · rw [abs_lt]; constructor <;> norm_num

axiom pb800 : ℝ
axiom pb800_bar : (pm 6.5 0.7).mem pb800
axiom pb1200 : ℝ
axiom pb1200_bar : (pm 8.3 0.8).mem pb1200
axiom pb1600 : ℝ
axiom pb1600_bar : (pm 10.1 1.0).mem pb1600
axiom fe1200 : ℝ
axiom fe1200_bar : (pm 1.7 0.2).mem fe1200

theorem more_energy_outside_error_bar : pb1600 < 2 * pb800 := by
  have a : pb1600 ≤ (10.1 : ℝ) + 1.0 := pb1600_bar.2
  have b : (6.5 : ℝ) - 0.7 ≤ pb800 := pb800_bar.1
  linarith

theorem heavy_target : 3 * fe1200 < pb1200 := by
  have a : fe1200 ≤ (1.7 : ℝ) + 0.2 := fe1200_bar.2
  have b : (8.3 : ℝ) - 0.8 ≤ pb1200 := pb1200_bar.1
  linarith

theorem temperature : (2.7 : ℝ) ^ 2 < 200 / 26 ∧ (200 / 26 : ℝ) < (2.8 : ℝ) ^ 2 := by norm_num

theorem beam : (6.2e15 : ℝ) < 1e-3 / e ∧ 1e-3 / e < (6.3e15 : ℝ) ∧ (1.5e17 : ℝ) < 25 * (1e-3 / e) ∧
    25 * (1e-3 / e) < (1.6e17 : ℝ) := by unfold e; norm_num

theorem pulse : (16.6 : ℝ) < 1000 / 60 ∧ (1000 / 60 : ℝ) < (16.7 : ℝ) := by norm_num

theorem flight : (9.0 : ℝ) < 20 / 2200 * 1000 ∧ (20 / 2200 * 1000 : ℝ) < (9.1 : ℝ) := by norm_num

end

end WikiPhysics.SpallationReaction
