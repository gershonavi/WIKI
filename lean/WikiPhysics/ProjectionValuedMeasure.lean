import Mathlib

/-!
# Projection-valued measure — מידה ערכית-הטלה

* `sum_projection_orthogonal`: in any ring without 2-torsion, if P, Q and P + Q are idempotent then PQ = 0.
* `multiplicative`: with E = I + A, F = I + B and mutually annihilating idempotents, EF = I.
* `projections_*`: the worked 2×2 example: P₁, P₃ are idempotent, orthogonal, sum to 1 and rebuild A.
* `probabilities`: 0.9 and 0.1; `mean_value`: 2.8 in both ways.
* `functional_calculus`: (aP₁ + bP₃)(cP₁ + dP₃) = acP₁ + bdP₃.
* `position_*`: the integrals 1, 3/4 and 2/3 for the density 2x on [0,1].
* `inefficient_detector`: 0.8·P₃ is not idempotent.

No experimental axiom: this is a mathematical article. The general spectral theorem is not proved here.
-/

namespace WikiPhysics.ProjectionValuedMeasure

noncomputable section

open Matrix

theorem sum_projection_orthogonal {R : Type*} [Ring R] (h2 : ∀ r : R, r + r = 0 → r = 0) (P Q : R)
    (hP : P * P = P) (hQ : Q * Q = Q) (hS : (P + Q) * (P + Q) = P + Q) : P * Q = 0 := by
  have a : P * Q + Q * P = 0 := by
    have e : (P + Q) * (P + Q) = P * P + (P * Q + Q * P) + Q * Q := by noncomm_ring
    rw [e, hP, hQ] at hS
    have : P + (P * Q + Q * P) + Q = (P + Q) + (P * Q + Q * P) := by abel
    rw [this] at hS
    exact add_left_cancel (a := P + Q) (by rw [hS, add_zero])
  have b : P * Q + P * Q * P = 0 := by
    have e : P * (P * Q + Q * P) = P * P * Q + P * Q * P := by noncomm_ring
    rw [a, mul_zero, hP] at e
    exact e.symm
  have c : P * Q * P = 0 := by
    apply h2
    have e : (P * Q + P * Q * P) * P = P * Q * P + P * Q * (P * P) := by noncomm_ring
    rw [b, zero_mul, hP] at e
    exact e.symm
  rw [c, add_zero] at b
  exact b

theorem multiplicative {R : Type*} [Ring R] (I A B : R) (hI : I * I = I) (h1 : I * B = 0)
    (h2 : A * I = 0) (h3 : A * B = 0) : (I + A) * (I + B) = I := by
  rw [add_mul, mul_add, mul_add, hI, h1, h2, h3]; simp

def A : Matrix (Fin 2) (Fin 2) ℚ := !![2, 1; 1, 2]
def P1 : Matrix (Fin 2) (Fin 2) ℚ := !![1/2, -1/2; -1/2, 1/2]
def P3 : Matrix (Fin 2) (Fin 2) ℚ := !![1/2, 1/2; 1/2, 1/2]

theorem projections_idempotent : P1 * P1 = P1 ∧ P3 * P3 = P3 ∧ P1 * P3 = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (ext i j; fin_cases i <;> fin_cases j <;> simp [P1, P3, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num)

theorem projections_sum : P1 + P3 = 1 ∧ (1 : ℚ) • P1 + (3 : ℚ) • P3 = A := by
  refine ⟨?_, ?_⟩ <;>
    (ext i j; fin_cases i <;> fin_cases j <;> simp [P1, P3, A] <;> norm_num)

theorem probabilities :
    ((1 / 2 * 1 + 1 / 2 * 2) ^ 2 + (1 / 2 * 1 + 1 / 2 * 2) ^ 2) / 5 = (0.9 : ℚ) ∧
      ((1 / 2 * 1 - 1 / 2 * 2) ^ 2 + (-1 / 2 * 1 + 1 / 2 * 2) ^ 2) / 5 = (0.1 : ℚ) := by
  constructor <;> norm_num

theorem mean_value : (1 * 0.1 + 3 * 0.9 : ℚ) = 2.8 ∧ (1 * (2 * 1 + 1 * 2) + 2 * (1 * 1 + 2 * 2) : ℚ) / 5 = 2.8 := by
  constructor <;> norm_num

theorem functional_calculus {R : Type*} [CommRing R] (P Q a b c d : R) (hP : P * P = P) (hQ : Q * Q = Q)
    (h : P * Q = 0) : (a * P + b * Q) * (c * P + d * Q) = a * c * P + b * d * Q := by
  linear_combination a * c * hP + b * d * hQ + (a * d + b * c) * h

theorem position_norm : ∫ x in (0 : ℝ)..1, 2 * x = 1 := by
  rw [intervalIntegral.integral_const_mul, integral_id]; norm_num

theorem position_half : ∫ x in (1 / 2 : ℝ)..1, 2 * x = 3 / 4 := by
  rw [intervalIntegral.integral_const_mul, integral_id]; norm_num

theorem position_mean : ∫ x in (0 : ℝ)..1, 2 * x ^ 2 = 2 / 3 := by
  rw [intervalIntegral.integral_const_mul, integral_pow]; norm_num

theorem inefficient_detector : ((0.8 : ℚ) * (1 / 2)) * (0.8 * (1 / 2)) + (0.8 * (1 / 2)) * (0.8 * (1 / 2))
    ≠ 0.8 * (1 / 2) ∧ (0.8 : ℚ) * 0.9 = 0.72 := by
  constructor <;> norm_num

end

end WikiPhysics.ProjectionValuedMeasure
