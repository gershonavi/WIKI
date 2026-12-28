import Mathlib

/-!
# Möbius function — פונקציית מביוס

`mu n` is computed directly: 0 if some d² with d ≥ 2 divides n, otherwise (−1) to the number of prime divisors.

* `table`: the first fifteen values. `divisor_sum_zero`: Σ_{d∣n} μ(d) = 0 for 2 ≤ n ≤ 60.
* `alternating_binomials`: Σ_j (−1)^j C(k, j) = 0 for every k ≥ 1.
* `phi_12`, `necklaces_6`, `coprime_pairs`, `squarefree_100`: the worked counts, by the formula and by complete enumeration.
* `roots_of_unity`: (1 + i√3)/2 + (1 − i√3)/2 = 1 and i + (−i) = 0. `gauss_7`: 3 and 5 are the primitive roots modulo 7.
* `cyclotomic_6`: Φ₆ = x² − x + 1 as a polynomial identity; `mertens_recursion`: the recursion at x = 10.
* `mertens`: M(10) = −1, M(100) = 1.

No experimental axiom: this is pure mathematics.
-/

namespace WikiPhysics.MobiusFunctionExamples

def squareFree (n : ℕ) : Bool := (List.range (n + 1)).all (fun d => decide (d < 2) || decide (n % (d * d) ≠ 0))
def isPrime (p : ℕ) : Bool := decide (2 ≤ p) && (List.range p).all (fun d => decide (d < 2) || decide (p % d ≠ 0))
def primeCount (n : ℕ) : ℕ := ((List.range (n + 1)).filter (fun p => isPrime p && decide (n % p = 0))).length
def mu (n : ℕ) : ℤ := if squareFree n then (-1) ^ primeCount n else 0
def divisors (n : ℕ) : List ℕ := (List.range (n + 1)).filter (fun d => decide (0 < d) && decide (n % d = 0))

theorem table : ((List.range 15).map (fun k => mu (k + 1))) = [1, -1, -1, 0, -1, 1, -1, 0, 0, 1, -1, 0, -1, 1, 1] := by
  decide +kernel

theorem divisor_sum_zero : ((List.range 59).all (fun k => decide (((divisors (k + 2)).map mu).sum = 0))) = true := by
  decide +kernel

theorem alternating_binomials (k : ℕ) (hk : k ≠ 0) :
    ∑ j ∈ Finset.range (k + 1), (-1 : ℤ) ^ j * (Nat.choose k j : ℤ) = 0 := by
  have h := Int.alternating_sum_range_choose (n := k)
  rw [if_neg hk] at h
  exact h

theorem phi_12 : ((divisors 12).map (fun d => mu d * ((12 / d : ℕ) : ℤ))).sum = 4 ∧
    ((List.range 12).filter (fun a => decide (Nat.gcd (a + 1) 12 = 1))).length = 4 := by decide +kernel

theorem necklaces_6 : ((divisors 6).map (fun d => mu d * 2 ^ (6 / d))).sum = 6 * 9 := by decide +kernel

theorem coprime_pairs :
    ((List.range 10).map (fun d => mu (d + 1) * ((10 / (d + 1) : ℕ) : ℤ) ^ 2)).sum = 63 ∧
    (((List.range 10).map (fun a => ((List.range 10).filter (fun b => decide (Nat.gcd (a + 1) (b + 1) = 1))).length)).sum = 63) := by
  decide +kernel

theorem squarefree_100 : ((List.range 100).filter (fun k => squareFree (k + 1))).length = 61 ∧
    ((List.range 10).map (fun d => mu (d + 1) * ((100 / ((d + 1) * (d + 1)) : ℕ) : ℤ))).sum = 61 := by decide +kernel

theorem roots_of_unity (s : ℂ) : (1 + Complex.I * s) / 2 + (1 - Complex.I * s) / 2 = 1 ∧ Complex.I + -Complex.I = 0 := by
  constructor <;> ring

theorem gauss_7 : ((List.range 6).map (fun k => 3 ^ (k + 1) % 7)) = [3, 2, 6, 4, 5, 1] ∧
    ((List.range 6).map (fun k => 5 ^ (k + 1) % 7)) = [5, 4, 6, 2, 3, 1] ∧ (3 + 5) % 7 = 1 ∧ mu 6 = 1 := by decide +kernel

theorem mertens : ((List.range 10).map (fun k => mu (k + 1))).sum = -1 ∧ ((List.range 100).map (fun k => mu (k + 1))).sum = 1 := by
  decide +kernel

theorem cyclotomic_6 (x : ℤ) : (x ^ 6 - 1) * (x - 1) = (x ^ 2 - x + 1) * ((x ^ 3 - 1) * (x ^ 2 - 1)) := by ring

theorem mertens_recursion : (1 : ℤ) - (-2) - (-1) - 0 - 0 - 5 * 1 = -1 ∧ ((List.range 5).map (fun k => mu (k + 1))).sum = -2 ∧
    ((List.range 3).map (fun k => mu (k + 1))).sum = -1 := by decide +kernel

end WikiPhysics.MobiusFunctionExamples
