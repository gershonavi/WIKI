import Mathlib

/-!
# Pure state and purity — מצב טהור

* `purity_one_iff`: for a probability vector, Σp² = 1 forces every p to be 0 or 1.
* `purity_upper`, `purity_lower`: 1/d ≤ Σp² ≤ 1.
* `bloch_purity`: tr ρ² = (1 + r²)/2 for the entries of a qubit density matrix.
* `mixture_vs_superposition`, `example_purity`, `example_eigen`: the worked matrices.
* `reduced_purity`: cos⁴α + sin⁴α = 1 − sin²(2α)/2, and its values at 30° (as 3/4, 1/4) and 45°.
* `swap_trace`: Σ ρ_ij ρ_ji = tr ρ².
* `entropy_bound`: −p ln p ≥ p(1 − p).
* `qubit_20mK`: hf/(2kT) for 5 GHz and 20 mK is between 5.99 and 6.00.

No experimental axiom: h and k_B are exact SI constants, and the states are illustrative.
-/

namespace WikiPhysics.PureState

noncomputable section

open Finset

theorem purity_upper {n : ℕ} (p : Fin n → ℝ) (h0 : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1) :
    ∑ i, p i ^ 2 ≤ 1 := by
  rw [← h1]
  apply Finset.sum_le_sum
  intro i _
  have hi : p i ≤ 1 := by
    rw [← h1]; exact Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ i)
  nlinarith [h0 i]

theorem purity_one_iff {n : ℕ} (p : Fin n → ℝ) (h0 : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
    (h2 : ∑ i, p i ^ 2 = 1) (i : Fin n) : p i = 0 ∨ p i = 1 := by
  have le1 : ∀ j, p j ≤ 1 := fun j => by
    rw [← h1]; exact Finset.single_le_sum (fun k _ => h0 k) (Finset.mem_univ j)
  have hs : ∑ j, p j * (1 - p j) = 0 := by
    have : ∑ j, p j * (1 - p j) = ∑ j, p j - ∑ j, p j ^ 2 := by
      rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro j _; ring
    rw [this, h1, h2]; norm_num
  have hz := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => mul_nonneg (h0 j) (by linarith [le1 j]))).mp hs i (Finset.mem_univ i)
  rcases mul_eq_zero.mp hz with h | h
  · exact Or.inl h
  · exact Or.inr (by linarith)

theorem purity_lower {n : ℕ} (p : Fin n → ℝ) (h1 : ∑ i, p i = 1) :
    1 ≤ (n : ℝ) * ∑ i, p i ^ 2 := by
  have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n))) (f := p)
  rw [h1] at h
  simpa using h

theorem bloch_purity (x y z : ℝ) :
    ((1 + z) / 2) ^ 2 + ((1 - z) / 2) ^ 2 + 2 * ((x / 2) ^ 2 + (y / 2) ^ 2)
      = (1 + (x ^ 2 + y ^ 2 + z ^ 2)) / 2 := by ring

theorem mixture_vs_superposition :
    (4 : ℝ) * (1 / 2) ^ 2 = 1 ∧ (2 : ℝ) * (1 / 2) ^ 2 = 1 / 2 := by constructor <;> norm_num

theorem example_purity :
    (0.8 : ℝ) ^ 2 + 0.2 ^ 2 + 2 * 0.3 ^ 2 = 0.86 ∧ (1 + (0.6 ^ 2 + 0.6 ^ 2 : ℝ)) / 2 = 0.86 := by
  constructor <;> norm_num

theorem example_eigen :
    (0.924 : ℝ) < (1 + Real.sqrt 0.72) / 2 ∧ (1 + Real.sqrt 0.72) / 2 < 0.9243 := by
  have a : (0.8485 : ℝ) < Real.sqrt 0.72 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have b : Real.sqrt 0.72 < 0.8486 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> linarith

theorem reduced_purity (a : ℝ) :
    Real.cos a ^ 4 + Real.sin a ^ 4 = 1 - Real.sin (2 * a) ^ 2 / 2 := by
  rw [Real.sin_two_mul]
  have h := Real.sin_sq_add_cos_sq a
  have h2 : Real.sin a ^ 2 = 1 - Real.cos a ^ 2 := by linarith
  have e : Real.sin a ^ 4 = (Real.sin a ^ 2) ^ 2 := by ring
  have e2 : (2 * Real.sin a * Real.cos a) ^ 2 = 4 * Real.sin a ^ 2 * Real.cos a ^ 2 := by ring
  rw [e, e2, h2]; ring

theorem reduced_values :
    (3 / 4 : ℝ) ^ 2 + (1 / 4) ^ 2 = 0.625 ∧ (1 / 2 : ℝ) ^ 2 + (1 / 2) ^ 2 = 0.5 := by
  constructor <;> norm_num

theorem swap_trace {n : ℕ} (r : Matrix (Fin n) (Fin n) ℂ) :
    ∑ i, ∑ j, r i j * r j i = Matrix.trace (r * r) := by
  simp [Matrix.trace, Matrix.mul_apply]

theorem entropy_bound (p : ℝ) (hp : 0 < p) : p * (1 - p) ≤ -(p * Real.log p) := by
  have h := Real.log_le_sub_one_of_pos hp
  nlinarith

theorem qubit_20mK :
    (5.99 : ℝ) < 6.62607015e-34 * 5e9 / (2 * 1.380649e-23 * 0.020) ∧
      6.62607015e-34 * 5e9 / (2 * 1.380649e-23 * 0.020) < (6.00 : ℝ) := by
  constructor <;> norm_num

end

end WikiPhysics.PureState
