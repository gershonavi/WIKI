import Mathlib

/-!
# Counterexample — דוגמה נגדית

* `negation`: ¬∀ is ∃¬. `divisible_24`: 12 is divisible by 4 and 6 but not by 24.
* `regions`: 1 + C(n,2) + C(n,4) for n = 1, …, 6 is 1, 2, 4, 8, 16, 31.
* `euler_primes`, `euler_fails`: n² + n + 41 is prime for n < 40 and equals 41² at n = 40.
* `fermat_five`, `mersenne_eleven`: factorisations. `pseudoprime_341`, `pseudoprime_smallest`: 341 is the first composite n
  dividing 2ⁿ − 2.
* `goldbach_5777`: 5777 is not p + 2k². `lander_parkin`: the identity of fifth powers.
* `zero_divisor`, `not_commutative`: 2 × 2 matrices. `simpson`: the reversal of the averages.
* `ball_leaves_box`: the ball between the corner balls sticks out of the box in dimension 10.
* `abs_not_differentiable`: |x| has no derivative at 0 (Mathlib).

No experimental axiom: this is mathematics.
-/

namespace WikiPhysics.CounterexampleGallery

theorem negation {α : Type*} (P : α → Prop) : (¬ ∀ x, P x) ↔ ∃ x, ¬ P x := not_forall

theorem divisible_24 : ¬ ∀ n : ℕ, 4 ∣ n ∧ 6 ∣ n → 24 ∣ n := by
  intro h
  have := h 12 ⟨by norm_num, by norm_num⟩
  revert this; norm_num

theorem regions : (List.range 6).map (fun k => 1 + Nat.choose (k + 1) 2 + Nat.choose (k + 1) 4) = [1, 2, 4, 8, 16, 31] := by decide

/-- trial division by d < 80, enough for p < 6400 -/
def isPrime (p : ℕ) : Bool := decide (2 ≤ p) && (List.range 80).all (fun d => decide (d < 2) || decide (p < d * d) || decide (p % d ≠ 0))

theorem euler_primes : (List.range 40).all (fun n => isPrime (n * n + n + 41)) = true := by decide +kernel

theorem euler_fails : 40 ^ 2 + 40 + 41 = 41 ^ 2 := by norm_num

theorem fermat_five : 2 ^ 32 + 1 = 641 * 6700417 ∧ 641 = 5 * 2 ^ 7 + 1 ∧ 641 = 5 ^ 4 + 2 ^ 4 := by norm_num

theorem mersenne_eleven : 2 ^ 11 - 1 = 23 * 89 := by norm_num

theorem pseudoprime_341 : 341 = 11 * 31 ∧ 2 ^ 10 = 3 * 341 + 1 ∧ (2 ^ 341 - 2) % 341 = 0 := by decide +kernel

theorem pseudoprime_smallest :
    (List.range 341).all (fun n => decide (n < 2) || isPrime n || decide ((2 ^ n - 2) % n ≠ 0)) = true := by decide +kernel

theorem goldbach_5777 : isPrime 5777 = false ∧
    (List.range 54).all (fun k => ! isPrime (5777 - 2 * k * k)) = true ∧ 5777 < 2 * 54 * 54 := by decide +kernel

theorem lander_parkin : 27 ^ 5 + 84 ^ 5 + 110 ^ 5 + 133 ^ 5 = 144 ^ 5 := by norm_num

theorem zero_divisor : (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℤ) * !![0, 1; 0, 0] = 0 := by decide

theorem not_commutative : (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℤ) * !![0, 0; 1, 0] ≠ !![0, 0; 1, 0] * !![0, 1; 0, 0] := by decide

theorem simpson : (234 : ℚ) / 270 < 81 / 87 ∧ (55 : ℚ) / 80 < 192 / 263 ∧ ((81 : ℚ) + 192) / (87 + 263) < (234 + 55) / (270 + 80) := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

theorem abs_not_differentiable : ¬ DifferentiableAt ℝ (fun x : ℝ => |x|) 0 := not_differentiableAt_abs_zero

/-- the middle ball has radius √n − 1: equal to 2 at n = 9 and larger than 2 at n = 10 -/
theorem ball_leaves_box : Real.sqrt 9 - 1 = 2 ∧ 2 < Real.sqrt 10 - 1 := by
  constructor
  · rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  · have h : (3 : ℝ) < Real.sqrt 10 := Real.lt_sqrt_of_sq_lt (by norm_num)
    linarith

theorem hollow_cube : (16 : ℤ) - 24 + 12 = 4 := by norm_num

end WikiPhysics.CounterexampleGallery
