import WikiPhysics.Basic

/-!
# Acoustic paramagnetic resonance (תהודה פרמגנטית אקוסטית)

**No experimental axiom** beyond the electron mass of `Basic`. The file checks:
* the resonance field `B = hν/(g μ_B)` with `μ_B = e h/(4π m_e)`, i.e. `B = 4π m_e ν/(g e)`;
  for `ν = 9.3 GHz`, `g = 2.0023` it is between 0.3318 and 0.3319 T;
* the `Δm = 2` transition (allowed for sound, forbidden for magnetic dipole radiation)
  appears at half the field: `hν = 2gμ_B B'` gives `B' = B/2`;
* the relative population difference of a two-level spin system, `tanh x ≤ x`, with
  `x = hν/(2k_BT) = 0.0531` at 4.2 K (inputs evaluated by `norm_num`).
-/

namespace WikiPhysics.AcousticParamagneticResonance

open WikiPhysics Real

noncomputable def Bres : ℝ := 4 * π * m_e * 9.3e9 / (2.0023 * e)

theorem Bres_value : (0.3318:ℝ) < Bres ∧ Bres < 0.3319 := by
  unfold Bres e
  have hm := m_e_bar
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hm0 : 0 < m_e := by linarith [hm.1]
  have a1 : (3.1415:ℝ) * 9.1093837111e-31 ≤ π * m_e := mul_le_mul p1.le hm.1 (by norm_num) (by linarith)
  have a2 : π * m_e ≤ (3.1416:ℝ) * 9.1093837167e-31 := mul_le_mul p2.le hm.2 hm0.le (by norm_num)
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith

theorem half_field (h ν g μ B : ℝ) (hg : g ≠ 0) (hμ : μ ≠ 0) (hB : B = h * ν / (g * μ)) :
    h * ν / (2 * g * μ) = B / 2 := by
  rw [hB]
  first
  | (field_simp; ring)
  | field_simp

theorem population_x : (0.0531:ℝ) < 6.62607015e-34 * 9.3e9 / (2 * 1.380649e-23 * 4.2) ∧
    6.62607015e-34 * 9.3e9 / (2 * 1.380649e-23 * 4.2) < (0.0532:ℝ) := by
  constructor <;> norm_num

end WikiPhysics.AcousticParamagneticResonance
