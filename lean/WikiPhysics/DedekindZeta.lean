import Mathlib

/-!
# Dedekind zeta function — פונקציית זטא של דדקינד

* `local_factors`: ramified, split and inert primes all give 1/((1−x)(1−χx)) with χ = 0, 1, −1.
* `two_squares`: for 1 ≤ n ≤ 13 the number of (a, b) with a² + b² = n is 4(#divisors ≡ 1 − #divisors ≡ 3 mod 4), checked by enumeration.
* `norm_mul`: the norm of Gaussian integers is multiplicative; `split_five`, `ramified_two`, `six_two_ways`.
* `residue_gauss`, `residue_sqrt_neg5`: the class number formula for the values of the table; `class_number_from_L`.
* `split_half`: 11 primes 4k+1 and 13 primes 4k+3 below 100.

Pure mathematics; no experimental axiom. **Not checked:** analytic continuation, the functional equation, the class number formula itself, special values.
-/

namespace WikiPhysics.DedekindZeta

noncomputable section

theorem local_factors (x : ℝ) (h1 : 1 - x ≠ 0) (h2 : 1 + x ≠ 0) :
    1 / (1 - x) * (1 / (1 - 0 * x)) = 1 / (1 - x) ∧ 1 / (1 - x) * (1 / (1 - 1 * x)) = 1 / (1 - x) ^ 2 ∧
    1 / (1 - x) * (1 / (1 - (-1) * x)) = 1 / (1 - x ^ 2) := by
  refine ⟨by simp, ?_, ?_⟩
  · rw [one_mul, one_div_mul_one_div, sq]
  · rw [one_div_mul_one_div]
    congr 1; ring

/-- number of integer pairs with a² + b² = n, |a|, |b| ≤ 3 -/
def reps (n : ℕ) : ℕ := ((Finset.range 7 ×ˢ Finset.range 7).filter fun p : ℕ × ℕ => ((p.1 : ℤ) - 3) ^ 2 + ((p.2 : ℤ) - 3) ^ 2 = (n : ℤ)).card
/-- divisors of n that are r modulo 4 -/
def divs (r n : ℕ) : ℕ := ((Finset.range (n + 1)).filter fun d : ℕ => d ∣ n ∧ d % 4 = r).card

theorem two_squares : ∀ n : Fin 13, reps (n.val + 1) + 4 * divs 3 (n.val + 1) = 4 * divs 1 (n.val + 1) := by
  decide +kernel

theorem norm_mul (a b c d : ℤ) : (a * c - b * d) ^ 2 + (a * d + b * c) ^ 2 = (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by ring

theorem split_five : (2 + Complex.I) * (2 - Complex.I) = 5 := by
  linear_combination -Complex.I_sq

theorem ramified_two : -Complex.I * (1 + Complex.I) ^ 2 = 2 := by
  linear_combination (-Complex.I - 2) * Complex.I_sq

/-- r stands for √−5 -/
theorem six_two_ways (r : ℂ) (h : r ^ 2 = -5) : (1 + r) * (1 - r) = 2 * 3 := by
  linear_combination -h

theorem residue_gauss : 2 ^ 0 * (2 * Real.pi) ^ 1 * 1 * 1 / (4 * Real.sqrt 4) = Real.pi / 4 := by
  have : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  rw [this]; ring

theorem residue_sqrt_neg5 (s : ℝ) (hs : s ≠ 0) : 2 ^ 0 * (2 * Real.pi) ^ 1 * 2 * 1 / (2 * (2 * s)) = Real.pi / s := by
  first | (field_simp; done) | (field_simp; ring1)

theorem class_number_from_L : (1.99 : ℝ) < 1.405 / 0.7025 ∧ (1.405 / 0.7025 : ℝ) < 2.01 := by constructor <;> norm_num

theorem split_half : ((Finset.range 100).filter fun p => p.Prime ∧ p % 4 = 1).card = 11 ∧
    ((Finset.range 100).filter fun p => p.Prime ∧ p % 4 = 3).card = 13 := by
  constructor <;> decide +kernel

end

end WikiPhysics.DedekindZeta
