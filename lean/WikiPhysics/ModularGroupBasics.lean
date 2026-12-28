import Mathlib

/-!
# Modular group — החבורה המודולרית

* `relations`: S² = −1 and (S T)³ = −1; `word`: (7 5; 4 3) = T² S T⁴ S T.
* `imaginary_part`: the numerator identity behind Im(γτ) = Im τ/|cτ + d|².
* `reduce_example`: the four steps from (8 + i)/20 to 1/2 + i, as identities of complex numbers cleared of denominators.
* `reaches_fundamental_domain`: every point of ℍ has a translate in the fundamental domain (Mathlib).
* `ping_S`, `pong_V`, `pong_V_inv`, `V_cubed`: the sign steps of the free-product proof.
* `golden_fixed`, `cat_trace`; `count_two`, `index_formula`.
* `reduced_forms_23`: the reduced forms of discriminant −23.

Pure mathematics, so there is no experimental axiom. **Not proved here:** the full free-product structure, the area π/3, and the general index formula.
-/

namespace WikiPhysics.ModularGroupBasics

open Matrix

def S : Matrix (Fin 2) (Fin 2) ℤ := !![0, -1; 1, 0]
def T : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 0, 1]

theorem relations : S * S = !![-1, 0; 0, -1] ∧ (S * T) * (S * T) * (S * T) = !![-1, 0; 0, -1] := by
  unfold S T; constructor <;> decide

theorem word : (T * T) * S * (T * T * T * T) * S * T = !![7, 5; 4, 3] := by
  unfold S T; decide

theorem determinants : S.det = 1 ∧ T.det = 1 := by
  unfold S T; constructor <;> simp [Matrix.det_fin_two]

/-- Im((aτ + b)(c τ̄ + d)) = (ad − bc) y for τ = x + i y -/
theorem imaginary_part (a b c d x y : ℝ) : a * y * (c * x + d) - (a * x + b) * (c * y) = (a * d - b * c) * y := by ring

/-- z w = −1 for the two applications of S -/
theorem reduce_example : ((8 : ℚ) * (-32) - 1 * 4) / (20 * 13) = -1 ∧ ((8 : ℚ) * 4 + 1 * (-32)) = 0 ∧ (-32 / 13 + 2 : ℚ) = -6 / 13 ∧
    ((-6 : ℚ) * (3 / 2) - 4 * 1) / 13 = -1 ∧ ((-6 : ℚ) * 1 + 4 * (3 / 2)) = 0 ∧ (3 / 2 - 1 : ℚ) = 1 / 2 := by norm_num

open scoped Modular in
theorem reaches_fundamental_domain (z : UpperHalfPlane) : ∃ g : Matrix.SpecialLinearGroup (Fin 2) ℤ, g • z ∈ ModularGroup.fd :=
  ModularGroup.exists_smul_mem_fd z

theorem ping_S (x : ℝ) (h : 0 < x) : -1 / x < 0 := div_neg_of_neg_of_pos (by norm_num) h

theorem pong_V (x : ℝ) (h : x < 0) : 0 < 1 - 1 / x := by
  have := one_div_neg.mpr h
  linarith

theorem pong_V_inv (x : ℝ) (h : x < 0) : 0 < 1 / (1 - x) := one_div_pos.mpr (by linarith)

theorem V_cubed : (T * S) * (T * S) * (T * S) = !![-1, 0; 0, -1] := by unfold S T; decide

/-- the fixed points of (2 1; 1 1) -/
theorem golden_fixed (x : ℝ) (h : x + 1 ≠ 0) : (2 * x + 1) / (x + 1) = x ↔ x ^ 2 - x - 1 = 0 := by
  rw [div_eq_iff h]
  constructor <;> intro h1 <;> linarith

theorem cat_trace : (2 : ℤ) + 1 = 3 ∧ (3 : ℤ) ^ 2 - 4 = 5 := by norm_num

theorem count_two : (Finset.univ.filter (fun m : Fin 2 × Fin 2 × Fin 2 × Fin 2 => (m.1.val * m.2.2.2.val + 2 * 2 - m.2.1.val * m.2.2.1.val) % 2 = 1)).card = 6 := by decide

theorem index_formula : (2 : ℕ) ^ 3 - 2 = 6 ∧ (3 : ℕ) ^ 3 - 3 = 24 ∧ (5 : ℕ) ^ 3 - 5 = 120 ∧ 4 ^ 3 * 3 / 4 = 48 ∧ 6 * 24 = 144 := by norm_num

/-- |b| ≤ a ≤ c and b² − 4ac = −23, with b ≥ 0 when |b| = a or a = c -/
theorem reduced_forms_23 (a b c : ℤ) (ha : 0 < a) (h1 : -a < b) (h2 : b ≤ a) (h3 : a ≤ c) (h : b ^ 2 - 4 * a * c = -23) :
    (a = 1 ∧ b = 1 ∧ c = 6) ∨ (a = 2 ∧ b = 1 ∧ c = 3) ∨ (a = 2 ∧ b = -1 ∧ c = 3) := by
  have h4 : a ≤ 2 := by
    by_contra hc
    have h5 : 3 ≤ a := by omega
    have h6 : 0 ≤ (a - b) * (a + b) := mul_nonneg (by linarith) (by linarith)
    have h7 : 0 ≤ a * (c - a) := mul_nonneg (by linarith) (by linarith)
    have h8 : 0 ≤ (a - 3) * (a + 3) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  interval_cases a
  · interval_cases b <;> first | omega | (norm_num at h; omega) | (norm_num at h)
  · interval_cases b <;> first | omega | (norm_num at h; omega) | (norm_num at h)

end WikiPhysics.ModularGroupBasics
