import WikiPhysics.Basic

/-!
# Quantum antidot (אנטי-נקודה קוונטית)

No experimental axiom. The electron density 3 × 10¹⁵ m⁻², the lattice period 300 nm and the
edge-state radius 150 nm are input numbers.

Exact checks:
* 2D Fermi wave number: with spin degeneracy, `n = k_F²/(2π)`, so `k_F = √(2πn)`;
  for `n = 3 × 10¹⁵ m⁻²` it is between 1.372 × 10⁸ and 1.374 × 10⁸ m⁻¹;
* cyclotron radius `R_c = ħk_F/(eB)`; the commensurability condition `2R_c = a` gives
  `B = 2ħk_F/(e a)`, between 0.602 and 0.603 T for a = 300 nm (with `k_F = 1.3729 × 10⁸`);
* Aharonov–Bohm period around one antidot, `ΔB = h/(e π r²)`, between 58.4 and 58.6 mT
  for r = 150 nm (h, e exact).
-/

namespace WikiPhysics.QuantumAntidot

open WikiPhysics Real

def hbar : ℝ := 1.054571817e-34

theorem fermi_wavenumber (n k : ℝ) (hk : 0 ≤ k) (h : n = k ^ 2 / (2 * π)) :
    k = Real.sqrt (2 * π * n) := by
  have hpi : π ≠ 0 := Real.pi_pos.ne'
  rw [h, show 2 * π * (k ^ 2 / (2 * π)) = k ^ 2 by field_simp, Real.sqrt_sq hk]

theorem kF_numeric :
    1.372e8 < Real.sqrt (2 * π * 3e15) ∧ Real.sqrt (2 * π * 3e15) < 1.374e8 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; nlinarith
  · rw [Real.sqrt_lt' (by norm_num)]; nlinarith

theorem commensurability_field :
    0.602 < 2 * hbar * 1.3729e8 / (e * 3e-7) ∧ 2 * hbar * 1.3729e8 / (e * 3e-7) < 0.603 := by
  unfold hbar e
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

theorem ab_period :
    0.0584 < h / e / (π * (150e-9) ^ 2) ∧ h / e / (π * (150e-9) ^ 2) < 0.0586 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have hp := Real.pi_pos
  unfold h e
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

end WikiPhysics.QuantumAntidot
