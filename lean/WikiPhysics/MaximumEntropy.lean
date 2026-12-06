import WikiPhysics.Basic

/-!
# Principle of maximum entropy (עקרון האנטרופיה המרבית)

* **Gibbs inequality, two outcomes.** For 0 < p < 1:
  p·log(1/(2p)) + (1 − p)·log(1/(2(1 − p))) ≤ 0, i.e. H(p, 1 − p) ≤ log 2 — the uniform
  distribution has the largest entropy. Proof: log x ≤ x − 1.
* **Wallis's multiplicities.** 12 quanta in 3 buckets: 12!/(4!4!4!) = 34 650 against
  12!/(6!3!3!) = 18 480 and 12!/(12!0!0!) = 1.
* **Jaynes's Brandeis dice.** Mean 4.5 instead of 3.5: the maximum-entropy distribution is
  pᵢ ∝ xⁱ with x = e^λ; x = 1.4493 gives mean between 4.4995 and 4.5005.
* **Lagrange-multiplier bookkeeping.** For pᵢ = e^{λfᵢ}/Z, log pᵢ = λfᵢ − log Z, so
  −Σ pᵢ log pᵢ = log Z − λ⟨f⟩ (proved for finite sums with Σ pᵢ = 1).
-/

namespace WikiPhysics.MaximumEntropy

theorem gibbs_two (p : ℝ) (h0 : 0 < p) (h1 : p < 1) :
    p * Real.log (1 / (2 * p)) + (1 - p) * Real.log (1 / (2 * (1 - p))) ≤ 0 := by
  have hq : 0 < 1 - p := by linarith
  have hp0 : p ≠ 0 := h0.ne'
  have hq0 : 1 - p ≠ 0 := hq.ne'
  have a := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / (2 * p) by positivity)
  have b := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / (2 * (1 - p)) by positivity)
  have a' : p * Real.log (1 / (2 * p)) ≤ p * (1 / (2 * p) - 1) := mul_le_mul_of_nonneg_left a h0.le
  have b' : (1 - p) * Real.log (1 / (2 * (1 - p))) ≤ (1 - p) * (1 / (2 * (1 - p)) - 1) :=
    mul_le_mul_of_nonneg_left b hq.le
  have ea : p * (1 / (2 * p) - 1) = 1 / 2 - p := by
    first | (field_simp; ring) | field_simp
  have eb : (1 - p) * (1 / (2 * (1 - p)) - 1) = 1 / 2 - (1 - p) := by
    first | (field_simp; ring) | field_simp
  linarith

theorem wallis_counts :
    Nat.factorial 12 / (Nat.factorial 4 * Nat.factorial 4 * Nat.factorial 4) = 34650 ∧
    Nat.factorial 12 / (Nat.factorial 6 * Nat.factorial 3 * Nat.factorial 3) = 18480 ∧
    Nat.factorial 12 / (Nat.factorial 12 * Nat.factorial 0 * Nat.factorial 0) = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> first | decide | norm_num [Nat.factorial] | rfl

theorem brandeis_mean :
    (4.4995 : ℝ) < (1 * 1.4493 + 2 * 1.4493 ^ 2 + 3 * 1.4493 ^ 3 + 4 * 1.4493 ^ 4 + 5 * 1.4493 ^ 5 + 6 * 1.4493 ^ 6) /
      (1.4493 + 1.4493 ^ 2 + 1.4493 ^ 3 + 1.4493 ^ 4 + 1.4493 ^ 5 + 1.4493 ^ 6) ∧
    (1 * 1.4493 + 2 * 1.4493 ^ 2 + 3 * 1.4493 ^ 3 + 4 * 1.4493 ^ 4 + 5 * 1.4493 ^ 5 + 6 * (1.4493 : ℝ) ^ 6) /
      (1.4493 + 1.4493 ^ 2 + 1.4493 ^ 3 + 1.4493 ^ 4 + 1.4493 ^ 5 + 1.4493 ^ 6) < 4.5005 := by
  constructor <;> norm_num

open Finset in
theorem gibbs_entropy_identity {n : ℕ} (p f : Fin n → ℝ) (lam logZ : ℝ)
    (hlog : ∀ i, Real.log (p i) = lam * f i - logZ) (hsum : ∑ i, p i = 1) :
    -∑ i, p i * Real.log (p i) = logZ - lam * ∑ i, p i * f i := by
  simp only [hlog]
  have : ∑ i, p i * (lam * f i - logZ) = lam * ∑ i, p i * f i - logZ * ∑ i, p i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_); ring
  rw [this, hsum]; ring

end WikiPhysics.MaximumEntropy
