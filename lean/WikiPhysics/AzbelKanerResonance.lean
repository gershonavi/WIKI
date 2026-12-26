import WikiPhysics.Basic

/-!
# Azbel–Kaner cyclotron resonance (תהודה ציקלוטרונית מסוג אזבל–קנר)

No new experimental axiom; the CODATA `m_e` bar is used. The copper parameters
(m* = 1.3 m_e, v_F = 1.57 × 10⁶ m/s, ρ(4 K) = 1.7 × 10⁻¹¹ Ω m, l = 0.1 mm) and the
frequency 36 GHz are input numbers.

Exact checks:
* resonance condition `ω = n ω_c` with `ω_c = eB/m*` gives `B_n = m*ω/(n e)` and
  `1/B_n = n e/(m* ω)`: the resonances are equally spaced in 1/B with period `e/(m* ω)`;
* for copper at 36 GHz: `B₁` between 1.671 and 1.673 T;
* cyclotron radius `m* v_F/(e B₁)` between 6.9 and 7.0 µm;
* classical skin depth `√(2ρ/(ωμ₀))` (μ₀ = 4π × 10⁻⁷) between 10.9 and 11.0 nm — far below
  the mean free path, so the skin effect is anomalous and `δ ≪ R_c`.
-/

namespace WikiPhysics.AzbelKanerResonance

open WikiPhysics Real

theorem resonance_fields (m ω e' B : ℝ) (n : ℕ) (hn : (n : ℝ) ≠ 0) (he : e' ≠ 0) (hB : B ≠ 0)
    (hm : m ≠ 0) (hω : ω ≠ 0) (h : ω = n * (e' * B / m)) :
    B = m * ω / (n * e') ∧ 1 / B = n * e' / (m * ω) := by
  have hB' : B = m * ω / (n * e') := by
    rw [h]; field_simp <;> ring
  refine ⟨hB', ?_⟩
  rw [hB']; field_simp <;> ring

noncomputable def B1 : ℝ := 1.3 * m_e * (2 * π * 3.6e10) / e

theorem copper_B1 : 1.671 < B1 ∧ B1 < 1.673 := by
  obtain ⟨m1, m2⟩ := m_e_bar
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have hm := m_e_pos
  unfold B1 e
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith [mul_pos hm Real.pi_pos]
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith [mul_pos hm Real.pi_pos]

theorem cyclotron_radius_bounds :
    6.9e-6 < 1.3 * 9.1093837e-31 * 1.57e6 / (e * 1.672) ∧
      1.3 * 9.1093837e-31 * 1.57e6 / (e * 1.672) < 7.0e-6 := by
  unfold e
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

theorem skin_depth :
    10.9e-9 < Real.sqrt (2 * 1.7e-11 / (2 * π * 3.6e10 * (4 * π * 1e-7))) ∧
      Real.sqrt (2 * 1.7e-11 / (2 * π * 3.6e10 * (4 * π * 1e-7))) < 11.0e-9 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have hp := Real.pi_pos
  have hsq : 0 < π ^ 2 := by positivity
  have e1 : 2 * 1.7e-11 / (2 * π * 3.6e10 * (4 * π * 1e-7)) = 2 * 1.7e-11 / (2 * 3.6e10 * 4 * 1e-7) / π ^ 2 := by
    field_simp <;> ring
  have p2a : (3.1415 : ℝ) ^ 2 < π ^ 2 := by nlinarith
  have p2b : π ^ 2 < (3.1416 : ℝ) ^ 2 := by nlinarith
  rw [e1]
  constructor
  · rw [Real.lt_sqrt (by norm_num), lt_div_iff₀ hsq]; nlinarith
  · rw [Real.sqrt_lt' (by norm_num), div_lt_iff₀ hsq]; nlinarith

end WikiPhysics.AzbelKanerResonance
