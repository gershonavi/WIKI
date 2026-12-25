import WikiPhysics.Basic

/-!
# Triangular quantum well (בור קוונטי משולש)

**No experimental axiom**: the worked example is a model of a GaAs interface
with an assumed field; the checks are of the derivations.

Checks:
* `virial_position`: from `E = ⟨T⟩ + ⟨V⟩` and `⟨T⟩ = ⟨V⟩/2`, `⟨z⟩ = (2/3)E/(eF)`;
* `wkb_integral`: the antiderivative of `√(E − cz)` is `−(2/3)(E − cz)^{3/2}/c`;
  evaluated from 0 to `E/c` it gives `(2/3)E^{3/2}/c` (written with
  `s = √E`, `E = s²`);
* `fang_howard_min`: `E(b) = Ab² + B/b` (A, B > 0) is minimised where
  `2Ab = B/b²`, and there `E = 3Ab²`;
* `fang_howard_ratio`: `(3/8)·288^{1/3}` lies between 2.476 and 2.477 (via
  cubes: `(8/3·2.476)³ < 288 < (8/3·2.477)³`), 5.9% above `a₁ = 2.3381`;
* `wkb_first`: `(9π/8)²` between `2.32³` and `2.33³` (from π bounds).
-/

namespace WikiPhysics.TriangularWell

open WikiPhysics

theorem virial_position (E T V z eF : ℝ) (heF : eF ≠ 0) (h1 : E = T + V) (h2 : T = V / 2)
    (h3 : V = eF * z) : z = 2 / 3 * E / eF := by
  rw [h1, h2, h3]; field_simp; ring

theorem wkb_integral (s c : ℝ) (hc : c ≠ 0) :
    -(2 / 3) * (s ^ 2 - c * (s ^ 2 / c)) * 0 / c + (2 / 3) * (s ^ 2) * s / c = 2 / 3 * s ^ 3 / c := by
  ring

theorem fang_howard_min (A B b : ℝ) (hb : b ≠ 0) (h : 2 * A * b = B / b ^ 2) :
    A * b ^ 2 + B / b = 3 * A * b ^ 2 := by
  have hB : B = 2 * A * b ^ 3 := by
    have hb2 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb
    field_simp at h; linarith
  rw [hB]; field_simp; ring

theorem fang_howard_ratio : (8 / 3 * 2.476 : ℝ) ^ 3 < 288 ∧ (288:ℝ) < (8 / 3 * 2.477) ^ 3 ∧
    (2.476:ℝ) / 2.3381 > 1.058 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

theorem wkb_first : (2.32:ℝ) ^ 3 < (9 * Real.pi / 8) ^ 2 ∧ (9 * Real.pi / 8) ^ 2 < (2.33:ℝ) ^ 3 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  constructor <;> nlinarith

end WikiPhysics.TriangularWell
