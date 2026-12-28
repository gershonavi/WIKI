import WikiPhysics.Basic

/-!
# Special unitary group (החבורה האוניטרית המיוחדת)

Exact statements:
* `det_phase`: a unitary complex matrix has |det| = 1; `count_dim`, `count_generators`, `sphere_steps`: N² - 1 three ways;
* `baryon`: for a 2 x 2 matrix the antisymmetric product of two vectors is multiplied by the determinant;
* `casimir`: `N C_F = (N² - 1)/2` gives C_F, equal to 3/4 and 4/3 for N = 2, 3; `pairs`: the three colour factors;
* `large_N`: `C_F = N/2 (1 - 1/N²)`.

Experiment (axiom with the published bar, BES, hep-ex/0605105):
* `R_uds` = 2.224 at 3.65 GeV; the bar 0.108 is the linear sum of the published 0.019 and 0.089 (our conservative choice).
* `three_colours_within_error_bar`, `two_and_four_outside_error_bar`, with a gluon correction of 10 % (αs from memory).
-/

namespace WikiPhysics.SpecialUnitaryGroup

noncomputable section

open Matrix

theorem det_phase {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (h : Uᴴ * U = 1) : star U.det * U.det = 1 := by
  have h1 := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one] at h1
  exact h1

/-- 2N² real numbers, N + N(N-1) orthonormality conditions, one for the determinant -/
theorem count_dim (N : ℤ) : 2 * N ^ 2 - (N + N * (N - 1)) - 1 = N ^ 2 - 1 := by ring

theorem count_generators (N : ℤ) : N * (N - 1) + (N - 1) = N ^ 2 - 1 := by ring

theorem sphere_steps (N : ℤ) : (2 * N - 1) + ((N - 1) ^ 2 - 1) = N ^ 2 - 1 := by ring

/-- `ε q r = q₁ r₂ - q₂ r₁` transforms with `det U = a d - b c` -/
theorem baryon (a b c d q1 q2 r1 r2 : ℂ) :
    (a * q1 + b * q2) * (c * r1 + d * r2) - (c * q1 + d * q2) * (a * r1 + b * r2) =
      (a * d - b * c) * (q1 * r2 - q2 * r1) := by ring

def CF (N : ℝ) : ℝ := (N ^ 2 - 1) / (2 * N)

theorem casimir (N C : ℝ) (hN : N ≠ 0) (h : N * C = (N ^ 2 - 1) / 2) : C = CF N := by
  unfold CF
  rw [eq_div_iff (by simpa using hN)]
  linarith

theorem casimir_values : CF 2 = 3 / 4 ∧ CF 3 = 4 / 3 ∧ 3 / CF 3 = 9 / 4 := by
  unfold CF; refine ⟨?_, ?_, ?_⟩ <;> norm_num

/-- colour octet pair: `(N - 2 C_F)/2 = 1/(2N)` -/
theorem pairs (N : ℝ) (hN : N ≠ 0) : (N - 2 * CF N) / 2 = 1 / (2 * N) := by
  unfold CF
  first
    | (field_simp; ring)
    | field_simp

theorem large_N (N : ℝ) (hN : N ≠ 0) : CF N = N / 2 * (1 - 1 / N ^ 2) := by
  unfold CF
  first
    | (field_simp; ring)
    | field_simp

/-! ## The number of colours -/

axiom R_uds : ℝ
axiom R_uds_bar : (pm 2.224 0.108).mem R_uds

/-- `N (4/9 + 1/9 + 1/9) (1 + 0.10)` -/
def R_th (N : ℝ) : ℝ := N * (4 / 9 + 1 / 9 + 1 / 9) * 1.10

theorem three_colours_within_error_bar : (pm 2.224 0.108).mem (R_th 3) := by
  unfold R_th
  constructor <;> norm_num [pm]

theorem two_and_four_outside_error_bar : R_th 2 < R_uds ∧ R_uds < R_th 4 := by
  have h1 : (2.224 - 0.108 : ℝ) ≤ R_uds := R_uds_bar.1
  have h2 : R_uds ≤ (2.224 + 0.108 : ℝ) := R_uds_bar.2
  have e2 : R_th 2 < 1.47 := by unfold R_th; norm_num
  have e4 : (2.9 : ℝ) < R_th 4 := by unfold R_th; norm_num
  norm_num at h1 h2
  constructor <;> linarith

end

end WikiPhysics.SpecialUnitaryGroup
