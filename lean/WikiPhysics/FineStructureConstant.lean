import WikiPhysics.Basic

/-!
# Fine-structure constant — קבוע המבנה הדק

* `definition_value`: e²/(4π ε₀ ħ c) from the exact e, h, c and ε₀ = 8.8541878188e−12 F/m lies between 1/137.05 and 1/137.02 (coarse bounds for π).
* `bohr_velocity`: m v² r = K and m v r = ħ give v = K/ħ; `energy_ratio`; `length_ladder`.
* `dirac_expansion_two`: the α⁴ terms of the levels j = 1/2 and 3/2 of n = 2 differ by α⁴/32 (units m c²); `splitting_formula`.
* `running`: the lepton and hadron numbers of the article give 1/α ≈ 129 at the Z mass.

**Experimental axioms, published bars** (all as 1/α or as stated):
* electron magnetic moment 137.035999166(15) (Fan et al. 2023); rubidium recoil 137.035999206(11) (Morel et al. 2020);
  caesium recoil 137.035999046(27) (Parker et al. 2018, value quoted from memory; it reproduces the published 5.5σ and 3.9σ tensions).
* `rb_cs_disagree`: the one-sigma bars of the two recoil measurements do not overlap, and `tension`: the distance is 5.4–5.6 combined sigmas.
* fine structure of antihydrogen, 10.88 ± 0.19 GHz (ALPHA 2020): `antihydrogen_within_error_bar`, with the input 1/α from the electron and
  c R∞ = 3.2898419602508e15 Hz (taken as exact here, its uncertainty is irrelevant).
* transmittance of graphene 97.7 ± 0.1 %: `graphene_within_error_bar` for (1 + πα/2)⁻².

**Not checked:** the Dirac equation, the QED series, the running formula itself, and the limits on a time variation.
-/

namespace WikiPhysics.FineStructureConstant

noncomputable section

open Real

theorem definition_value : (1 / 137.05 : ℝ) < e ^ 2 / (4 * π * 8.8541878188e-12 * (WikiPhysics.h / (2 * π)) * c) ∧
    e ^ 2 / (4 * π * 8.8541878188e-12 * (WikiPhysics.h / (2 * π)) * c) < (1 / 137.02 : ℝ) := by
  have hp : π ≠ 0 := Real.pi_ne_zero
  have key : 4 * π * 8.8541878188e-12 * (WikiPhysics.h / (2 * π)) * c = 2 * 8.8541878188e-12 * WikiPhysics.h * c := by
    first | (field_simp; done) | (field_simp; ring1)
  rw [key]
  unfold e WikiPhysics.h c
  constructor <;> norm_num

theorem energy_ratio (K hb c d : ℝ) (hd : d ≠ 0) (hh : hb ≠ 0) (hc : c ≠ 0) : (K / d) / (hb * c / d) = K / (hb * c) := by
  first | (field_simp; done) | (field_simp; ring1)

theorem bohr_velocity (m v r K hb : ℝ) (hh : hb ≠ 0) (h1 : m * v ^ 2 * r = K) (h2 : m * v * r = hb) : v = K / hb := by
  rw [eq_div_iff hh, ← h2, ← h1]; ring

theorem length_ladder (hb m c a : ℝ) (hm : m ≠ 0) (hc : c ≠ 0) (ha : a ≠ 0) :
    a * (hb / (m * c * a)) = hb / (m * c) ∧ a ^ 2 * (hb / (m * c * a)) = a * (hb / (m * c)) := by
  constructor <;> first | (field_simp; done) | (field_simp; ring1)

/-- −α⁴/(2 n⁴) (n/k − 3/4) at n = 2 for k = 2 and k = 1 -/
theorem dirac_expansion_two (a : ℝ) :
    -(a ^ 4) / (2 * 2 ^ 4) * (2 / 2 - 3 / 4) - -(a ^ 4) / (2 * 2 ^ 4) * (2 / 1 - 3 / 4) = a ^ 4 / 32 := by ring

theorem splitting_formula (a E : ℝ) : a ^ 4 * E / 32 = a ^ 2 * (a ^ 2 * E / 2) / 16 := by ring

theorem second_order (y : ℝ) (hy : 0 ≤ y) : 1 - y / 2 ≤ 1 / Real.sqrt (1 + y) := by
  have h1 : 0 < Real.sqrt (1 + y) := Real.sqrt_pos.mpr (by linarith)
  rw [le_div_iff₀ h1]
  have h2 : Real.sqrt (1 + y) ≤ 1 + y / 2 := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  rcases le_or_gt 0 (1 - y / 2) with h3 | h3
  · calc (1 - y / 2) * Real.sqrt (1 + y) ≤ (1 - y / 2) * (1 + y / 2) := mul_le_mul_of_nonneg_left h2 h3
      _ ≤ 1 := by nlinarith
  · have : (1 - y / 2) * Real.sqrt (1 + y) < 0 := mul_neg_of_neg_of_pos h3 h1
    linarith

theorem running : |137.036 * (1 - (40.58 / (3 * 3.14159 * 137.036) + 0.0276)) - (129 : ℝ)| < 0.1 := by
  rw [abs_lt]; constructor <;> norm_num

axiom invE : ℝ
axiom invE_bar : (pm 137.035999166 0.000000015).mem invE
axiom invRb : ℝ
axiom invRb_bar : (pm 137.035999206 0.000000011).mem invRb
axiom invCs : ℝ
axiom invCs_bar : (pm 137.035999046 0.000000027).mem invCs
/-- zero-field 2P splitting of antihydrogen in GHz -/
axiom antiH : ℝ
axiom antiH_bar : (pm 10.88 0.19).mem antiH
/-- transmittance of one graphene layer -/
axiom graphene : ℝ
axiom graphene_bar : (pm 0.977 0.001).mem graphene

theorem rb_cs_disagree : invCs < invRb := by
  have h1 := invRb_bar.1
  have h2 := invCs_bar.2
  dsimp only [pm] at h1 h2
  linarith

theorem tension : (5.4 : ℝ) ^ 2 * (11 ^ 2 + 27 ^ 2) < 160 ^ 2 ∧ (160 : ℝ) ^ 2 < 5.6 ^ 2 * (11 ^ 2 + 27 ^ 2) := by norm_num

theorem invE_coarse : (137.0359 : ℝ) < invE ∧ invE < 137.0361 := by
  obtain ⟨h1, h2⟩ := invE_bar
  dsimp only [pm] at h1 h2
  constructor <;> linarith

/-- α² c R∞ / 16 in GHz -/
theorem antihydrogen_within_error_bar : (pm 10.88 0.19).mem (3289841.9602508 / (16 * invE ^ 2)) := by
  obtain ⟨h1, h2⟩ := invE_coarse
  have a1 : (137.0359 : ℝ) ^ 2 < invE ^ 2 := by gcongr
  have a2 : invE ^ 2 < (137.0361 : ℝ) ^ 2 := by
    have h0 : 0 ≤ invE := by linarith
    gcongr
  have h0 : 0 < 16 * invE ^ 2 := by nlinarith
  norm_num at a1 a2
  constructor
  · show (10.88 : ℝ) - 0.19 ≤ _
    rw [le_div_iff₀ h0]; linarith
  · show _ ≤ (10.88 : ℝ) + 0.19
    rw [div_le_iff₀ h0]; linarith

theorem pi_alpha : (0.02292 : ℝ) < π / invE ∧ π / invE < 0.02293 := by
  obtain ⟨h1, h2⟩ := invE_coarse
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have h0 : 0 < invE := by linarith
  constructor
  · rw [lt_div_iff₀ h0]; linarith
  · rw [div_lt_iff₀ h0]; linarith

theorem graphene_within_error_bar : (pm 0.977 0.001).mem (1 / (1 + π / invE / 2) ^ 2) := by
  obtain ⟨h1, h2⟩ := pi_alpha
  set x := π / invE with hx
  have h0 : 0 < (1 + x / 2) ^ 2 := by positivity
  constructor
  · show (0.977 : ℝ) - 0.001 ≤ _
    rw [le_div_iff₀ h0]; nlinarith
  · show _ ≤ (0.977 : ℝ) + 0.001
    rw [div_le_iff₀ h0]; nlinarith

end

end WikiPhysics.FineStructureConstant
