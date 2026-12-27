import Mathlib

/-!
# Egyptian fraction — שבר מצרי

* `examples`, `more_examples`, `rhind`, `five_121`: the decompositions printed in the article (exact rational
  arithmetic), including the five-term greedy expansion of 5/121.
* `greedy_step`, `greedy_numerator`: a/b − 1/n = (an − b)/(bn), and if a(n − 1) < b then an − b < a: the
  numerators strictly decrease, which is why the greedy method stops.
* `split`: 1/n = 1/(n+1) + 1/(n(n+1)). `two_terms`: d₁ + d₂ = a·k with b = d₁e₁ = d₂e₂ gives
  a/b = 1/(k e₁) + 1/(k e₂).
* `sylvester`: 1/2 + 1/3 + 1/7 + 1/43 = 1805/1806. `sylvester_step`: the remainder after 1/s is 1/(s(s−1)).
* `erdos_straus_3_mod_4`: 4/(4k+3) = 1/(k+1) + 1/((4k+3)(k+1)).
* `three_sevenths`: the only divisors of 7 are 1 and 7, and 3 does not divide 1 + 7.
Not proved here: the converse of the two-term criterion, Croot's theorem, and the Erdős–Straus conjecture (open).
No experimental axiom: the article is pure mathematics.
-/

namespace WikiPhysics.EgyptianFraction

theorem examples : (5 : ℚ) / 8 = 1 / 2 + 1 / 8 ∧ (3 : ℚ) / 7 = 1 / 3 + 1 / 11 + 1 / 231 ∧
    (7 : ℚ) / 15 = 1 / 3 + 1 / 8 + 1 / 120 ∧ (4 : ℚ) / 5 = 1 / 2 + 1 / 4 + 1 / 20 ∧
    (7 : ℚ) / 12 = 1 / 3 + 1 / 4 ∧ (8 : ℚ) / 11 = 1 / 2 + 1 / 6 + 1 / 22 + 1 / 66 ∧
    (2 : ℚ) / 7 = 1 / 4 + 1 / 28 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

theorem more_examples : (5 : ℚ) / 4 = 1 / 2 + 1 / 3 + 1 / 4 + 1 / 6 ∧
    (3 : ℚ) / 7 = 1 / 3 + 1 / 12 + 1 / 84 ∧ (8 : ℚ) / 11 = 1 / 2 + 1 / 5 + 1 / 37 + 1 / 4070 ∧
    (1 : ℚ) = 1 / 2 + 1 / 3 + 1 / 7 + 1 / 42 ∧ (1 : ℚ) / 3 = 1 / 5 + 1 / 10 + 1 / 30 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

theorem rhind : (2 : ℚ) / 15 = 1 / 10 + 1 / 30 ∧
    (2 : ℚ) / 101 = 1 / 101 + 1 / 202 + 1 / 303 + 1 / 606 := by
  constructor <;> norm_num

theorem five_121 : (5 : ℚ) / 121 = 1 / 33 + 1 / 121 + 1 / 363 ∧
    (5 : ℚ) / 121 = 1 / 25 + 1 / 757 + 1 / 763309 + 1 / 873960180913 + 1 / 1527612795642093418846225 := by
  constructor <;> norm_num

theorem greedy_step (a b n : ℚ) (hb : b ≠ 0) (hn : n ≠ 0) : a / b - 1 / n = (a * n - b) / (b * n) := by
  rw [div_sub_div _ _ hb hn, mul_one]

theorem greedy_numerator (a b n : ℤ) (h : a * (n - 1) < b) : a * n - b < a := by linarith

theorem split (n : ℚ) (h : n ≠ 0) (h1 : n + 1 ≠ 0) : 1 / n = 1 / (n + 1) + 1 / (n * (n + 1)) := by
  rw [div_add_div _ _ h1 (mul_ne_zero h h1), div_eq_div_iff h (mul_ne_zero h1 (mul_ne_zero h h1))]
  ring

theorem two_terms (a k d1 d2 e1 e2 b : ℚ) (h : d1 + d2 = a * k) (h1 : b = d1 * e1) (h2 : b = d2 * e2)
    (hk : k ≠ 0) (he1 : e1 ≠ 0) (he2 : e2 ≠ 0) (hb : b ≠ 0) :
    a / b = 1 / (k * e1) + 1 / (k * e2) := by
  have s1 : 1 / (k * e1) = d1 / (k * b) := by
    rw [div_eq_div_iff (mul_ne_zero hk he1) (mul_ne_zero hk hb), h1]; ring
  have s2 : 1 / (k * e2) = d2 / (k * b) := by
    rw [div_eq_div_iff (mul_ne_zero hk he2) (mul_ne_zero hk hb), h2]; ring
  rw [s1, s2, ← add_div, h, div_eq_div_iff hb (mul_ne_zero hk hb)]
  ring

theorem sylvester : (1 : ℚ) / 2 + 1 / 3 + 1 / 7 + 1 / 43 = 1805 / 1806 := by norm_num

/-- If 1/(s−1) is left before the term 1/s, then 1/(s(s−1)) is left after it. -/
theorem sylvester_step (s : ℚ) (h : s ≠ 0) (h1 : s - 1 ≠ 0) :
    1 / (s - 1) - 1 / s = 1 / (s * (s - 1)) := by
  rw [div_sub_div _ _ h1 h, div_eq_div_iff (mul_ne_zero h1 h) (mul_ne_zero h h1)]
  ring

theorem erdos_straus_3_mod_4 (k : ℕ) :
    (4 : ℚ) / (4 * k + 3) = 1 / (k + 1) + 1 / ((4 * k + 3) * (k + 1)) := by
  have a : (4 * (k : ℚ) + 3) ≠ 0 := by positivity
  have b : ((k : ℚ) + 1) ≠ 0 := by positivity
  rw [div_add_div _ _ b (mul_ne_zero a b), div_eq_div_iff a (mul_ne_zero b (mul_ne_zero a b))]
  ring

theorem three_sevenths : Nat.divisors 7 = {1, 7} ∧ ¬ (3 ∣ 1 + 7) := by
  constructor
  · decide +kernel
  · norm_num

end WikiPhysics.EgyptianFraction
