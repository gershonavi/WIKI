import WikiPhysics.Basic

/-!
# Natanzon class (מחלקת נטנזון)

**No experimental axiom**: this is a classification of exactly solvable
potentials (mathematical physics); the checks are of the derivation steps.

Checks:
* `schwarzian_const`: for `z' = 2z(1 − z)` (so `z'' = (2 − 4z) z'`,
  `z''' = −4z'² + (2 − 4z) z''`), the Schwarzian `z'''/z' − (3/2)(z''/z')²` equals `−2`
  (whenever `z' ≠ 0`);
* `invariant_times_zp2`: `4z²(1 − z)² · I(z)` is
  `(1 − λ²)(1 − z)² + (1 − μ²)z² + (1 − λ² − μ² + ν²) z(1 − z)`;
* `rosen_morse_decomposition`: with `z = (1 + t)/2` this, minus 1, equals
  `−(λ² + μ²)/2 + (λ² − μ²)t/2 − (1 − ν²)(1 − t²)/4`;
* `poschl_teller_depth`: `((2s + 1)² − 1)/4 = s(s + 1)`;
* `levels_s_2_5`: `E_n = −(s − n)²` for `s = 5/2` gives −25/4, −9/4, −1/4, and
  `n = 3` exceeds `s`;
* `susy_partner`: with `W = s·T`, `T' = 1 − T²`: `W² − W' − s² = −s(s + 1)(1 − T²)` and
  `W² + W' − s² = −s(s − 1)(1 − T²)` (shape invariance, `sech² = 1 − tanh²`).
-/

namespace WikiPhysics.NatanzonClass

open WikiPhysics

theorem schwarzian_const (z : ℝ) (h : 2 * z * (1 - z) ≠ 0) :
    let z1 := 2 * z * (1 - z)
    let z2 := (2 - 4 * z) * z1
    let z3 := -4 * z1 ^ 2 + (2 - 4 * z) * z2
    z3 / z1 - 3 / 2 * (z2 / z1) ^ 2 = -2 := by
  intro z1 z2 z3
  have hz1 : z1 ≠ 0 := h
  have e1 : z3 / z1 = -4 * z1 + (2 - 4 * z) ^ 2 := by
    simp only [z3, z2]; first | (field_simp; ring) | field_simp
  have e2 : z2 / z1 = 2 - 4 * z := by
    simp only [z2]; field_simp
  rw [e1, e2]; simp only [z1]; ring

theorem invariant_times_zp2 (z l m n : ℝ) (h0 : z ≠ 0) (h1 : 1 - z ≠ 0) :
    4 * z ^ 2 * (1 - z) ^ 2 *
      ((1 - l ^ 2) / (4 * z ^ 2) + (1 - m ^ 2) / (4 * (1 - z) ^ 2) +
        (1 - l ^ 2 - m ^ 2 + n ^ 2) / (4 * z * (1 - z))) =
      (1 - l ^ 2) * (1 - z) ^ 2 + (1 - m ^ 2) * z ^ 2 + (1 - l ^ 2 - m ^ 2 + n ^ 2) * (z * (1 - z)) := by
  first | (field_simp; ring) | field_simp

theorem rosen_morse_decomposition (t l m n : ℝ) :
    let z := (1 + t) / 2
    (1 - l ^ 2) * (1 - z) ^ 2 + (1 - m ^ 2) * z ^ 2 + (1 - l ^ 2 - m ^ 2 + n ^ 2) * (z * (1 - z)) - 1 =
      -(l ^ 2 + m ^ 2) / 2 + (l ^ 2 - m ^ 2) / 2 * t - (1 - n ^ 2) / 4 * (1 - t ^ 2) := by
  intro z; simp only [z]; ring

theorem poschl_teller_depth (s : ℝ) : ((2 * s + 1) ^ 2 - 1) / 4 = s * (s + 1) := by ring

theorem levels_s_2_5 :
    -((5 / 2 : ℝ) - 0) ^ 2 = -25 / 4 ∧ -((5 / 2 : ℝ) - 1) ^ 2 = -9 / 4 ∧
    -((5 / 2 : ℝ) - 2) ^ 2 = -1 / 4 ∧ (5 / 2 : ℝ) < 3 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem susy_partner (s T : ℝ) :
    (s * T) ^ 2 - s * (1 - T ^ 2) - s ^ 2 = -(s * (s + 1)) * (1 - T ^ 2) ∧
    (s * T) ^ 2 + s * (1 - T ^ 2) - s ^ 2 = -(s * (s - 1)) * (1 - T ^ 2) := by
  constructor <;> ring

end WikiPhysics.NatanzonClass
