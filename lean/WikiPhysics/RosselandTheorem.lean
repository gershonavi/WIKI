import WikiPhysics.Basic

/-!
# Rosseland's theorem on cycles (משפט רוסלנד)

**No experimental axiom.** The theorem is a statement about rates in a diluted Planck
field; it predicts no single measured number. Proved here:
* `cycle_ratio`: with Einstein relations (absorption rate `(g_j/g_i) A_ji W n̄_ij`,
  emission rate `A_ji (1 + W n̄_ij)`), all atomic constants cancel and
  `N_I/N_II = n̄₁₃ (1 + W n̄₂₃)(1 + W n̄₁₂) / (W n̄₁₂ n̄₂₃ (1 + W n̄₁₃))`;
* `wien_limit`: with `n̄ = e^{-x}`, stimulated emission dropped and `x₁₃ = x₁₂ + x₂₃`,
  the ratio is exactly `1/W`;
* `detailed_balance`: at `W = 1`, with `n̄ = 1/(E − 1)` and `E₁₃ = E₁₂ E₂₃`, the ratio is
  exactly 1;
* the hydrogen example (T* = 50 000 K, W = 10⁻¹⁴): between 3.4 × 10¹³ and 3.45 × 10¹³.
-/

namespace WikiPhysics.RosselandTheorem

theorem cycle_ratio (g1 g2 g3 A21 A32 A31 W n12 n23 n13 n1 S2 S3 : ℝ)
    (hg1 : g1 ≠ 0) (hg2 : g2 ≠ 0) (hg3 : g3 ≠ 0) (h21 : A21 ≠ 0) (h32 : A32 ≠ 0) (h31 : A31 ≠ 0)
    (hW : W ≠ 0) (h12 : n12 ≠ 0) (h23 : n23 ≠ 0) (hn1 : n1 ≠ 0) (hS2 : S2 ≠ 0) (hS3 : S3 ≠ 0)
    (hd : 1 + W * n13 ≠ 0) :
    (n1 * (g3 / g1 * A31 * W * n13) * (A32 * (1 + W * n23) / S3) * (A21 * (1 + W * n12) / S2)) /
      (n1 * (g2 / g1 * A21 * W * n12) * (g3 / g2 * A32 * W * n23 / S2) * (A31 * (1 + W * n13) / S3))
    = n13 * (1 + W * n23) * (1 + W * n12) / (W * n12 * n23 * (1 + W * n13)) := by
  first
  | (field_simp; ring)
  | field_simp

theorem wien_limit (W x12 x23 : ℝ) (hW : W ≠ 0) :
    Real.exp (-(x12 + x23)) / (W * Real.exp (-x12) * Real.exp (-x23)) = 1 / W := by
  have h : Real.exp (-(x12 + x23)) = Real.exp (-x12) * Real.exp (-x23) := by
    rw [neg_add, Real.exp_add]
  rw [h]
  have h1 : Real.exp (-x12) ≠ 0 := Real.exp_ne_zero _
  have h2 : Real.exp (-x23) ≠ 0 := Real.exp_ne_zero _
  first
  | (field_simp; ring)
  | field_simp

theorem detailed_balance (E12 E23 : ℝ) (h12 : E12 - 1 ≠ 0) (h23 : E23 - 1 ≠ 0)
    (h13 : E12 * E23 - 1 ≠ 0) (hE12 : E12 ≠ 0) (hE23 : E23 ≠ 0) :
    (1 / (E12 * E23 - 1)) * (1 + 1 / (E23 - 1)) * (1 + 1 / (E12 - 1)) /
      ((1 / (E12 - 1)) * (1 / (E23 - 1)) * (1 + 1 / (E12 * E23 - 1))) = 1 := by
  have hx : (1:ℝ) + 1 / (E12 * E23 - 1) = E12 * E23 / (E12 * E23 - 1) := by
    first
    | (field_simp; ring)
    | field_simp
  have ha : (1:ℝ) + 1 / (E12 - 1) = E12 / (E12 - 1) := by
    first
    | (field_simp; ring)
    | field_simp
  have hb : (1:ℝ) + 1 / (E23 - 1) = E23 / (E23 - 1) := by
    first
    | (field_simp; ring)
    | field_simp
  rw [hx, ha, hb]
  first
  | (field_simp; ring)
  | field_simp

theorem hydrogen_example :
    (3.4e13:ℝ) < 9.668 * 0.5506 / (1e-14 * 15.54) ∧ (9.668:ℝ) * 0.5506 / (1e-14 * 15.54) < 3.45e13 := by
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

end WikiPhysics.RosselandTheorem
