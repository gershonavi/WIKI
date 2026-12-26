import WikiPhysics.Basic

/-!
# Dirac equation for graphene (משוואת דיראק לגרפן)

No experimental axiom. The hopping energy `t = 2.8 eV`, the C–C distance `a = 0.142 nm`,
the Fermi velocity `v = 10⁶ m/s` used in the examples, the carrier density and the decimal
values of `e` and `ħ` are input numbers.

Exact checks:
* the 2×2 Dirac–Weyl Hamiltonian `v (σ_x p_x + σ_y p_y)` has characteristic polynomial
  `E² - v²(p_x² + p_y²)`, because `(p_x - i p_y)(p_x + i p_y) = p_x² + p_y²`;
* the tight-binding Fermi velocity `3ta/(2ħ)` lies between 9.0 × 10⁵ and 9.1 × 10⁵ m/s;
* the first Landau level `v √(2eħB)` at 10 T lies between 0.114 and 0.115 eV (stated for the
  square);
* the Fermi energy `ħ v √(π n)` at `n = 10¹² cm⁻²` lies between 0.1166 and 0.1167 eV (square,
  with `ħ v = 6.582 × 10⁻¹⁰ eV m`).
-/

namespace WikiPhysics.GrapheneDirac

open Complex

/-- Off-diagonal product of the Dirac–Weyl Hamiltonian. -/
theorem offdiag_product (px py : ℂ) : (px - py * I) * (px + py * I) = px ^ 2 + py ^ 2 := by
  have h : (px - py * I) * (px + py * I) = px ^ 2 - py ^ 2 * (I * I) := by ring
  rw [h, I_mul_I]; ring

/-- Characteristic polynomial of `[[0, v(p_x - i p_y)], [v(p_x + i p_y), 0]]`. -/
theorem char_poly (E v px py : ℂ) :
    E * E - (v * (px - py * I)) * (v * (px + py * I)) = E ^ 2 - v ^ 2 * (px ^ 2 + py ^ 2) := by
  have h : (v * (px - py * I)) * (v * (px + py * I)) = v ^ 2 * ((px - py * I) * (px + py * I)) := by
    ring
  rw [h, offdiag_product]; ring

/-- Fermi velocity from tight binding (ħ = 6.582119569 × 10⁻¹⁶ eV s). -/
theorem fermi_velocity :
    (9.0e5 : ℝ) < 3 * 2.8 * 0.142e-9 / (2 * 6.582119569e-16) ∧
      3 * 2.8 * 0.142e-9 / (2 * 6.582119569e-16) < (9.1e5 : ℝ) := by
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

/-- First Landau level at 10 T, squared, with ħ = 1.054571817 × 10⁻³⁴ J s:
`(0.114 eV)² < v² · 2eħB < (0.115 eV)²` (energies in joules). -/
theorem landau_level_10T :
    (0.114 * 1.602176634e-19 : ℝ) ^ 2 < (1e6 : ℝ) ^ 2 * (2 * 1.602176634e-19 * 1.054571817e-34 * 10) ∧
      (1e6 : ℝ) ^ 2 * (2 * 1.602176634e-19 * 1.054571817e-34 * 10) < (0.115 * 1.602176634e-19 : ℝ) ^ 2 := by
  constructor <;> norm_num

/-- Fermi energy at `n = 10¹⁶ m⁻²`, squared, with `ħ v = 6.582 × 10⁻¹⁰ eV m`. -/
theorem fermi_energy :
    (0.1166 : ℝ) ^ 2 < (6.582e-10) ^ 2 * Real.pi * 1e16 ∧
      (6.582e-10 : ℝ) ^ 2 * Real.pi * 1e16 < (0.1167 : ℝ) ^ 2 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  constructor <;> nlinarith

end WikiPhysics.GrapheneDirac
