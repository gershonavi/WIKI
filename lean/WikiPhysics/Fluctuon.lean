import WikiPhysics.Basic

/-!
# Fluctuon (פלוקטואון)

No experimental axiom. The surface tension of liquid ⁴He (3.6 × 10⁻⁴ N/m) is an input number;
`h` exact and the CODATA `m_e` bar are used.

Exact checks:
* fluctuon model `E(R) = a/R² + bR³ − A`: at the stationary point `2a/R² = 3bR³` the energy is
  `E* = (5/3)·a/R*² − A`, so a bound fluctuon (`E* < 0`) needs `A > (5/3) a/R*²`;
* electron bubble in liquid helium, `E(R) = h²/(8mR²) + 4πR²σ`: stationary at `R⁴ = h²/(32π m σ)`,
  and there the two terms are equal (zero-point energy = surface energy);
* numerically `R⁴` lies between `1.33 × 10⁻³⁵` and `1.34 × 10⁻³⁵ m⁴`, i.e. `R ≈ 1.91 nm`
  (`1.90⁴ = 13.03` and `1.92⁴ = 13.59`, in units of 10⁻³⁶ m⁴).
-/

namespace WikiPhysics.Fluctuon

open WikiPhysics Real

theorem fluctuon_energy (a b A R : ℝ) (hR : R ≠ 0) (h : 2 * a / R ^ 2 = 3 * (b * R ^ 3)) :
    a / R ^ 2 + b * R ^ 3 - A = 5 / 3 * (a / R ^ 2) - A := by
  have hb : b * R ^ 3 = 2 / 3 * (a / R ^ 2) := by
    linear_combination (-1 / 3 : ℝ) * h
  rw [hb]; ring

theorem bound_condition (a A R : ℝ) (h : 5 / 3 * (a / R ^ 2) < A) : 5 / 3 * (a / R ^ 2) - A < 0 := by
  linarith

theorem bubble_equal_terms (hh m σ R : ℝ) (hm : m ≠ 0) (hR : R ≠ 0) (hσ : σ ≠ 0)
    (h4 : R ^ 4 = hh ^ 2 / (32 * π * m * σ)) :
    hh ^ 2 / (8 * m * R ^ 2) = 4 * π * R ^ 2 * σ := by
  have hpi : π ≠ 0 := Real.pi_pos.ne'
  have h2 : hh ^ 2 = 32 * π * m * σ * R ^ 4 := by
    rw [h4]; field_simp
  rw [h2]
  field_simp <;> ring

theorem bubble_radius :
    1.33e-35 < h ^ 2 / (32 * π * m_e * 3.6e-4) ∧ h ^ 2 / (32 * π * m_e * 3.6e-4) < 1.34e-35 := by
  obtain ⟨m1, m2⟩ := m_e_bar
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have hm := m_e_pos
  have hp := Real.pi_pos
  unfold h
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith [mul_pos hp hm]
  · rw [div_lt_iff₀ (by positivity)]; nlinarith [mul_pos hp hm]

theorem radius_bracket : (1.90 : ℝ) ^ 4 < 13.3 ∧ (13.4 : ℝ) < 1.92 ^ 4 := by
  constructor <;> norm_num

end WikiPhysics.Fluctuon
