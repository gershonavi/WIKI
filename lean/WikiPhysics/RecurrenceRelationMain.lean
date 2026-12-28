import Mathlib

/-!
# Recurrence relation — נוסחת נסיגה

* `hanoi`, `first_order`: the closed forms 2ⁿ − 1 and a* + rⁿ(a₀ − a*); `derangement_step`: the telescoping step.
* `power_solves`, `double_root`, `distinct_roots`: solutions of a(n) = p a(n−1) + q a(n−2); `double_root_example`, `period_six`,
  `with_forcing`: the worked examples; `binet`: Binet's formula (Mathlib's Fibonacci numbers).
* `newton_error`: xₙ₊₁ − √2 = (xₙ − √2)²/(2xₙ); `logistic_fixed`, `logistic_slope`: the fixed point and the slope 2 − r.
* `error_growth`: an error obeying δₙ₊₁ = −(n+1)δₙ has size n!·|δ₀|.
* `merge_sort`: T(2ᵏ) = k·2ᵏ; `catalan_small`, `mortgage`, `euler_steps`: arithmetic of the examples.

Pure mathematics, so no experimental axiom. **Not proved here:** the generating-function identities, the period doubling and chaos of the logistic map,
the values of the integrals Iₙ.
-/

namespace WikiPhysics.RecurrenceRelationMain

theorem hanoi (T : ℕ → ℤ) (h0 : T 0 = 0) (h : ∀ n, T (n + 1) = 2 * T n + 1) (n : ℕ) : T n = 2 ^ n - 1 := by
  induction n with
  | zero => rw [h0]; norm_num
  | succ n ih => rw [h, ih]; ring

theorem first_order (a : ℕ → ℝ) (r k s : ℝ) (hs : s = r * s + k) (h : ∀ n, a (n + 1) = r * a n + k) (n : ℕ) :
    a n = s + r ^ n * (a 0 - s) := by
  induction n with
  | zero => ring
  | succ n ih => rw [h, ih]; linear_combination -hs

theorem derangement_step (a b r R k : ℝ) (hR : R ≠ 0) (hr : r ≠ 0) (h : a = r * b + k) : a / (R * r) = b / R + k / (R * r) := by
  rw [h]
  first | (field_simp; ring1) | field_simp

theorem power_solves (x p q : ℝ) (h : x ^ 2 = p * x + q) (n : ℕ) : x ^ (n + 2) = p * x ^ (n + 1) + q * x ^ n := by
  linear_combination x ^ n * h

theorem double_root (x : ℝ) (n : ℕ) :
    ((n : ℝ) + 2) * x ^ (n + 2) = 2 * x * (((n : ℝ) + 1) * x ^ (n + 1)) - x ^ 2 * ((n : ℝ) * x ^ n) := by ring

theorem distinct_roots (a : ℕ → ℝ) (p q x y A B : ℝ) (hx : x ^ 2 = p * x + q) (hy : y ^ 2 = p * y + q)
    (h : ∀ n, a (n + 2) = p * a (n + 1) + q * a n) (h0 : a 0 = A + B) (h1 : a 1 = A * x + B * y) (n : ℕ) :
    a n = A * x ^ n + B * y ^ n ∧ a (n + 1) = A * x ^ (n + 1) + B * y ^ (n + 1) := by
  induction n with
  | zero => constructor
            · rw [h0]; ring
            · simpa using h1
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    have e : a (n + 1 + 1) = p * a (n + 1) + q * a n := h n
    rw [e, ih.1, ih.2]
    linear_combination (-A * x ^ n) * hx + (-B * y ^ n) * hy

theorem binet (n : ℕ) : (Nat.fib n : ℝ) = (Real.goldenRatio ^ n - Real.goldenConj ^ n) / Real.sqrt 5 := Real.coe_fib_eq n

theorem double_root_example (n : ℕ) :
    (1 + 2 * ((n : ℤ) + 2)) * 2 ^ (n + 2) = 4 * ((1 + 2 * ((n : ℤ) + 1)) * 2 ^ (n + 1)) - 4 * ((1 + 2 * (n : ℤ)) * 2 ^ n) := by ring

theorem period_six (a : ℕ → ℤ) (h : ∀ n, a (n + 2) = a (n + 1) - a n) (n : ℕ) : a (n + 6) = a n := by
  have h1 : a (n + 2) = a (n + 1) - a n := h n
  have h2 : a (n + 3) = a (n + 2) - a (n + 1) := h (n + 1)
  have h3 : a (n + 4) = a (n + 3) - a (n + 2) := h (n + 2)
  have h4 : a (n + 5) = a (n + 4) - a (n + 3) := h (n + 3)
  have h5 : a (n + 6) = a (n + 5) - a (n + 4) := h (n + 4)
  linarith

theorem with_forcing (C : ℝ) (n : ℕ) :
    C * 3 ^ (n + 1) - ((n : ℝ) + 1) - 3 / 2 = 3 * (C * 3 ^ n - n - 3 / 2) + 2 * ((n : ℝ) + 1) := by ring

theorem newton_error (x s : ℝ) (hx : x ≠ 0) (hs : s ^ 2 = 2) : (x + 2 / x) / 2 - s = (x - s) ^ 2 / (2 * x) := by
  have e : (x + 2 / x) / 2 - s - (x - s) ^ 2 / (2 * x) = (2 - s ^ 2) / (2 * x) := by
    first | (field_simp; ring1) | field_simp
  rw [hs, sub_self, zero_div] at e
  linarith

theorem logistic_fixed (r : ℝ) (hr : r ≠ 0) : r * (1 - 1 / r) * (1 - (1 - 1 / r)) = 1 - 1 / r := by
  first | (field_simp; done) | (field_simp; ring1)

theorem logistic_slope (r : ℝ) (hr : r ≠ 0) : r * (1 - 2 * (1 - 1 / r)) = 2 - r := by
  first | (field_simp; ring1) | field_simp

theorem error_growth (d : ℕ → ℝ) (h : ∀ n : ℕ, d (n + 1) = -((n : ℝ) + 1) * d n) (n : ℕ) : |d n| = Nat.factorial n * |d 0| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [h, abs_mul, ih, abs_neg, abs_of_nonneg (by positivity), Nat.factorial_succ]
    push_cast; ring

theorem merge_sort (T : ℕ → ℕ) (h0 : T 0 = 0) (h : ∀ k, T (k + 1) = 2 * T k + 2 ^ (k + 1)) (k : ℕ) : T k = k * 2 ^ k := by
  induction k with
  | zero => simpa using h0
  | succ k ih => rw [h, ih]; ring

theorem catalan_small : Nat.choose 6 3 / 4 = 5 ∧ Nat.choose 8 4 / 5 = 14 ∧ Nat.choose 10 5 / 6 = 42 ∧
    1 * 14 + 1 * 5 + 2 * 2 + 5 * 1 + 14 * 1 = 42 := by decide

theorem mortgage : |4000 * (1.004 : ℝ) ^ 240 / ((1.004 : ℝ) ^ 240 - 1) - 6490| < 1 := by
  rw [abs_lt]; constructor <;> norm_num

theorem euler_steps : (1 : ℝ) - 10 * 0.05 = 0.5 ∧ (1 : ℝ) - 10 * 0.15 = -0.5 ∧ (1 : ℝ) - 10 * 0.25 = -1.5 := by norm_num

end WikiPhysics.RecurrenceRelationMain
