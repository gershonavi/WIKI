import Mathlib

/-!
# Dirichlet series — טור דיריכלה

* `power_law`: (mn)^{−s} = m^{−s} n^{−s}, the reason why products of series are convolutions.
* `totient_sum`: Σ_{d∣n} φ(d) = n (Mathlib); `divisor_residue`: the algebra behind the main term x ln x + (2γ − 1)x.
* `divisor_count_twelve`: the coefficients computed in the article; `formal_inverse`: the recursion b₁ = 1, b₂ = b₃ = −1, b₄ = 0, b₆ = 1.
* `abel_summation`: summation by parts, in the form used for the half-plane theorem.
* `euler_factor`: 1 + x = (1 − x²)/(1 − x). `gaussian_25`, `gaussian_21`: Σ χ₄(d) and the direct count of x² + y² = n.
* `divisor_sum_100`: Σ_{n ≤ 100} d(n) = 482.
* `zeta_series`: Mathlib's ζ is the Dirichlet series of 1 for Re s > 1.

Pure mathematics, so no experimental axiom. **Not proved here:** the theorem on the half-plane of convergence as a whole, Landau's theorem,
Perron's formula, Dirichlet's theorem on primes in progressions.
-/

namespace WikiPhysics.DirichletSeriesMain



theorem power_law (m n : ℕ) (s : ℂ) : ((m : ℂ) * n) ^ (-s) = (m : ℂ) ^ (-s) * (n : ℂ) ^ (-s) := by
  exact_mod_cast Complex.natCast_mul_natCast_cpow m n (-s)

theorem zeta_series (s : ℂ) (hs : 1 < s.re) : riemannZeta s = ∑' n : ℕ, 1 / (n : ℂ) ^ s :=
  zeta_eq_tsum_one_div_nat_cpow hs

theorem totient_sum (n : ℕ) : ∑ d ∈ n.divisors, Nat.totient d = n := Nat.sum_totient n

theorem divisor_count_twelve : (Nat.divisors 12).card = 6 := by decide

theorem divisor_sum_100 : ∑ n ∈ Finset.Icc 1 100, (Nat.divisors n).card = 482 := by decide +kernel

/-- the recursion for the formal inverse of the constant sequence 1 -/
theorem formal_inverse (b : ℕ → ℤ) (h1 : b 1 = 1) (h2 : b 1 + b 2 = 0) (h3 : b 1 + b 3 = 0) (h4 : b 1 + b 2 + b 4 = 0)
    (h6 : b 1 + b 2 + b 3 + b 6 = 0) : b 2 = -1 ∧ b 3 = -1 ∧ b 4 = 0 ∧ b 6 = 1 := by omega

/-- summation by parts: Σ_{n<N} b_n c_n with partial sums B -/
theorem abel_summation (b c : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), b n * c n =
      (∑ k ∈ Finset.range (N + 1), b k) * c N + ∑ n ∈ Finset.range N, (∑ k ∈ Finset.range (n + 1), b k) * (c n - c (n + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (fun n => (∑ k ∈ Finset.range (n + 1), b k) * (c n - c (n + 1))) N,
      Finset.sum_range_succ b (N + 1)]
    ring

theorem euler_factor (x : ℝ) (h : 1 - x ≠ 0) : 1 + x = (1 - x ^ 2) / (1 - x) := by
  rw [eq_div_iff h]; ring

theorem geometric_factor (x : ℝ) (h0 : 0 ≤ x) (h1 : x < 1) : ∑' k : ℕ, x ^ k = (1 - x)⁻¹ := tsum_geometric_of_lt_one h0 h1

/-- the non-trivial character modulo 4 -/
def chi (n : ℕ) : ℤ := if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0

theorem chi_multiplicative : ∀ a ∈ Finset.range 4, ∀ b ∈ Finset.range 4, chi (a * b) = chi a * chi b := by decide

theorem chi_partial_sums : ∀ N ∈ Finset.range 9, (∑ n ∈ Finset.range N, chi n) ∈ ({0, 1} : Finset ℤ) := by decide

/-- number of representations n = x² + y² with −5 ≤ x, y ≤ 5 -/
def reps (n : ℤ) : ℕ := ((Finset.Icc (-5 : ℤ) 5 ×ˢ Finset.Icc (-5 : ℤ) 5).filter (fun p => p.1 ^ 2 + p.2 ^ 2 = n)).card

theorem gaussian_25 : ∑ d ∈ Nat.divisors 25, chi d = 3 ∧ reps 25 = 12 := by
  constructor <;> decide +kernel

theorem gaussian_21 : ∑ d ∈ Nat.divisors 21, chi d = 0 ∧ reps 21 = 0 := by
  constructor <;> decide +kernel

/-- the residue of ζ(s)² x^s/s at 1: the coefficient of (s−1)^{−1} in (1/u² + 2γ/u)(1 + (L−1)u) x -/
theorem divisor_residue (x L g u : ℝ) (hu : u ≠ 0) :
    (1 / u ^ 2 + 2 * g / u) * (x * (1 + (L - 1) * u)) = x / u ^ 2 + (x * (L - 1) + 2 * g * x) / u + 2 * g * x * (L - 1) := by
  field_simp
  ring

end WikiPhysics.DirichletSeriesMain
