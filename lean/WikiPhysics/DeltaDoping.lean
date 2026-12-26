import WikiPhysics.Basic

/-!
# Delta doping (סימום דלתא)

No new experimental axiom; the CODATA `m_e` bar is not needed for the bounds below. The sheet density
5 × 10¹² cm⁻², GaAs ε = 12.9, m* = 0.067 m_e and ε₀ = 8.8541878188 × 10⁻¹² are input numbers.

Exact checks:
* Gauss's law for a sheet of charge eN (before screening): the field jumps by `eN/(εε₀)`, and by
  symmetry it is `eN/(2εε₀)` on each side; the potential energy is a V-shaped well `eF|z|`;
* for N = 5 × 10¹⁶ m⁻², `F = eN/(2εε₀)` is between 3.50 × 10⁷ and 3.51 × 10⁷ V/m;
* WKB in the V-shaped well: `∫_{−z₀}^{z₀} k dz = (4/3)√(2m) E^{3/2}/(ħ e F)` and the condition
  `= (n + ½)π` gives `E_n^{3/2} = (3π/4)(n + ½) ħ e F/√(2m)` (algebraic rearrangement checked);
* the ratio of the first two levels is `(3/1)^{2/3}`, i.e. `(E₁/E₀)³ = 9`.
-/

namespace WikiPhysics.DeltaDoping

open WikiPhysics Real

theorem sheet_field (e' N ε : ℝ) (hε : ε ≠ 0) : e' * N / ε / 2 = e' * N / (2 * ε) := by
  field_simp <;> ring

theorem gaas_field :
    3.50e7 * (2 * 12.9 * 8.8541878188e-12) < e * 5e16 ∧
      e * 5e16 < 3.51e7 * (2 * 12.9 * 8.8541878188e-12) := by
  unfold e; constructor <;> norm_num

/-- `X = √(2m) E^{3/2}`: the WKB condition solved for X. -/
theorem wkb_level (X F hb n : ℝ) (hF : F ≠ 0) (hb0 : hb ≠ 0)
    (h : 4 / 3 * X / (hb * F) = (n + 1 / 2) * π) :
    X = 3 * π / 4 * (n + 1 / 2) * hb * F := by
  rw [div_eq_iff (mul_ne_zero hb0 hF)] at h
  linear_combination (3 / 4 : ℝ) * h

theorem level_ratio (C : ℝ) : (C * (1 + 1 / 2)) ^ 2 / (C * (0 + 1 / 2)) ^ 2 = 9 ∨ C = 0 := by
  by_cases hC : C = 0
  · right; exact hC
  · left; field_simp <;> ring

end WikiPhysics.DeltaDoping
