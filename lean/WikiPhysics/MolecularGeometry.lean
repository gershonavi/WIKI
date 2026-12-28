import WikiPhysics.Basic

/-!
# Molecular geometry (גאומטריה מולקולרית)

Exact statements:
* `three_bonds`: `cos²α + sin²α cos 120° = (3 cos²α - 1)/2`; `tetrahedral`: the solution other than 1 is `-1/3`;
* `hybrid`: orthogonality `1 + λ cos θ = 0`; values for λ = 1, 2, 3;
* `half_angle`: `I_b / I_a · m_O / M = (x/h)²` for a bent molecule XY₂;
* `degrees_of_freedom`.

Experiment (axioms): rotational constants A and B of H₂¹⁶O (NIST Triatomic Spectral Database), 835840.288 ± 1.0 and
435351.717 ± 0.9 MHz: published bars.
* `angle_within_error_bar`: tan²(θ/2) lies between 1.704 and 1.706 (θ = 105.1°, the effective ground state angle);
* `tetrahedral_outside_error_bar`: the tetrahedral value 2 is excluded.
The angles of the table and the dipole moment were not checked.
-/

namespace WikiPhysics.MolecularGeometry

noncomputable section

theorem three_bonds (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) : c ^ 2 + s ^ 2 * (-1 / 2) = (3 * c ^ 2 - 1) / 2 := by
  have : s ^ 2 = 1 - c ^ 2 := by linarith
  rw [this]; ring

theorem tetrahedral (c : ℝ) (h : c = (3 * c ^ 2 - 1) / 2) (h1 : c ≠ 1) : c = -1 / 3 := by
  have h2 : (c - 1) * (3 * c + 1) = 0 := by linarith [(by ring : (c - 1) * (3 * c + 1) = 3 * c ^ 2 - 2 * c - 1)]
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact absurd (by linarith) h1
  · linarith

theorem hybrid (l c : ℝ) (hl : l ≠ 0) (h : 1 + l * c = 0) : c = -1 / l := by
  field_simp
  linarith

/-- share of s character for cos θ = -1/4 -/
theorem water_s : (1 : ℝ) / (1 + 4) = 0.2 ∧ (1 : ℝ) + 4 * (-0.25) = 0 := by norm_num

theorem half_angle (mH mO x h : ℝ) (h1 : mH ≠ 0) (h2 : mO ≠ 0) (h3 : h ≠ 0) (h4 : 2 * mH + mO ≠ 0) :
    (2 * mH * x ^ 2) / (2 * mH * mO / (2 * mH + mO) * h ^ 2) * (mO / (2 * mH + mO)) = (x / h) ^ 2 := by
  field_simp

theorem degrees_of_freedom : 3 * 3 - 6 = 3 ∧ 3 * 12 - 6 = 30 ∧ 3 * 3 - 5 = 4 := by norm_num

/-! ## Water -/

axiom A : ℝ
axiom A_bar : (pm 835840.288 1).mem A
axiom B : ℝ
axiom B_bar : (pm 435351.717 0.9).mem B

theorem angle_within_error_bar :
    (1.704 : ℝ) < A / B * (15.994915 / 18.010565) ∧ A / B * (15.994915 / 18.010565) < (1.706 : ℝ) := by
  have a1 : (835840.288 - 1 : ℝ) ≤ A := A_bar.1
  have a2 : A ≤ (835840.288 + 1 : ℝ) := A_bar.2
  have b1 : (435351.717 - 0.9 : ℝ) ≤ B := B_bar.1
  have b2 : B ≤ (435351.717 + 0.9 : ℝ) := B_bar.2
  norm_num at a1 a2 b1 b2
  have hB : (0 : ℝ) < B := by linarith
  have e : A / B * (15.994915 / 18.010565) = A * (15.994915 / 18.010565) / B := by ring
  rw [e]
  constructor
  · rw [lt_div_iff₀ hB]; norm_num; linarith
  · rw [div_lt_iff₀ hB]; norm_num; linarith

theorem tetrahedral_outside_error_bar : A / B * (15.994915 / 18.010565) < (2 : ℝ) - 0.29 := by
  have := angle_within_error_bar.2
  linarith

end

end WikiPhysics.MolecularGeometry
