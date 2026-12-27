import Mathlib

/-!
# Divisor function — פונקציית מחלקים

* `twelve`, `table_small`: d and σ from the list of divisors (computed by the kernel).
* `three_sixty`, `five_thousand_forty`: the product formula on the two worked examples (arithmetic of the factors).
* `prime_power_sum`: (p − 1)(1 + p + … + p^a) = p^{a+1} − 1.
* `euclid_perfect`: if q = 2^{k+1} − 1 then (2^{k+1} − 1)(q + 1) = 2·(2^k·q).
* `sigma7_identity`: σ₇(n) = σ₃(n) + 120 Σ σ₃(m)σ₃(n−m) for n = 2, 3, 4.
* `euler_recursion_12`: the pentagonal recursion for σ(12).
* `hyperbola_100`: Σ_{n≤100} d(n) = 482 by the hyperbola method.
* `perfect_numbers`: 6 and 28.
* `recover_factors`: p, q from pq and σ.

Robin's theorem, Grönwall's theorem and the modular-form proof are quoted, not proved. No experimental axiom.
* `amicable`: 220 and 284; `aliquot_12`: 12 → 16 → 15 → 9 → 4 → 3 → 1; `twenty_four_divisors`: 360, 420 and 480 have 24 divisors.
* `abundancy_12`: the sum of the reciprocals of the divisors of 12 is 28/12; `sigma_phi`: σ + φ = 2(n+1) for n = pq.
-/

namespace WikiPhysics.DivisorFunctionExamples

set_option maxRecDepth 20000

/-- divisors by direct search -/
def divs (n : ℕ) : List ℕ := (List.range (n + 1)).filter (fun d => decide (0 < d) && decide (n % d = 0))
def tau (n : ℕ) : ℕ := (divs n).length
def sig (z n : ℕ) : ℕ := ((divs n).map (fun d => d ^ z)).sum

theorem twelve : divs 12 = [1, 2, 3, 4, 6, 12] ∧ tau 12 = 6 ∧ sig 1 12 = 28 ∧ sig 2 12 = 210 := by decide

theorem table_small :
    (tau 7, tau 8, tau 9, tau 10) = (2, 4, 3, 4) ∧ (sig 1 7, sig 1 8, sig 1 9, sig 1 10) = (8, 15, 13, 18) := by decide

theorem perfect_numbers : sig 1 6 = 2 * 6 ∧ sig 1 28 = 2 * 28 := by decide

theorem three_sixty : 2 ^ 3 * 3 ^ 2 * 5 = 360 ∧ (3 + 1) * (2 + 1) * (1 + 1) = 24 ∧
    (1 + 2 + 4 + 8) * (1 + 3 + 9) * (1 + 5) = 1170 := by norm_num

theorem five_thousand_forty : 2 ^ 4 * 3 ^ 2 * 5 * 7 = 5040 ∧
    (1 + 2 + 4 + 8 + 16) * (1 + 3 + 9) * (1 + 5) * (1 + 7) = 19344 := by norm_num

theorem prime_power_sum (p : ℤ) (a : ℕ) :
    (p - 1) * ∑ i ∈ Finset.range (a + 1), p ^ i = p ^ (a + 1) - 1 := by
  induction a with
  | zero => simp
  | succ a ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

theorem euclid_perfect (k : ℕ) (q : ℤ) (h : q = 2 ^ (k + 1) - 1) :
    (2 ^ (k + 1) - 1) * (q + 1) = 2 * (2 ^ k * q) := by
  rw [h]; ring

theorem sigma7_identity :
    sig 7 2 = sig 3 2 + 120 * (sig 3 1 * sig 3 1) ∧
      sig 7 3 = sig 3 3 + 120 * (sig 3 1 * sig 3 2 + sig 3 2 * sig 3 1) ∧
      sig 7 4 = sig 3 4 + 120 * (sig 3 1 * sig 3 3 + sig 3 2 * sig 3 2 + sig 3 3 * sig 3 1) := by decide

theorem euler_recursion_12 : sig 1 12 + sig 1 7 + sig 1 5 = sig 1 11 + sig 1 10 + 12 := by decide

theorem hyperbola_100 :
    2 * (100 / 1 + 100 / 2 + 100 / 3 + 100 / 4 + 100 / 5 + 100 / 6 + 100 / 7 + 100 / 8 + 100 / 9 + 100 / 10)
      - 10 ^ 2 = 482 := by decide

theorem recover_factors (p q : ℤ) (h1 : p * q = 91) (h2 : p + q = 112 - 91 - 1) :
    (p - 7) * (p - 13) = 0 := by
  have : q = 20 - p := by linarith
  rw [this] at h1
  linear_combination -h1

theorem amicable : sig 1 220 - 220 = 284 ∧ sig 1 284 - 284 = 220 := by decide +kernel

theorem aliquot_12 : sig 1 12 - 12 = 16 ∧ sig 1 16 - 16 = 15 ∧ sig 1 15 - 15 = 9 ∧ sig 1 9 - 9 = 4 ∧ sig 1 4 - 4 = 3 ∧
    sig 1 3 - 3 = 1 := by decide +kernel

theorem twenty_four_divisors : tau 360 = 24 ∧ tau 420 = 24 ∧ tau 480 = 24 := by decide +kernel

theorem abundancy_12 : (1 : ℚ) + 1 / 2 + 1 / 3 + 1 / 4 + 1 / 6 + 1 / 12 = 28 / 12 := by norm_num

theorem sigma_phi (p q : ℤ) : (p + 1) * (q + 1) + (p - 1) * (q - 1) = 2 * (p * q + 1) := by ring


end WikiPhysics.DivisorFunctionExamples
