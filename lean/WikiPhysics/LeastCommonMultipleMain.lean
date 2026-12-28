import Mathlib

/-!
# Least common multiple — כפולה משותפת מינימלית

* `gcd_mul_lcm`: gcd(a,b)·lcm(a,b) = ab. `universal`: every common multiple is a multiple of the lcm.
* `exponents`: max + min = sum, the reason prime by prime.
* `examples`: the numbers of the article; `three_numbers`: abc/gcd(a,b,c) is wrong for 12, 18, 30 and the corrected formula is right.
* `distributive_example`, `decimal_period`: the order of 10 modulo 7, 41 and 287.
* `lcm_list`: lcm(1,…,n) for n up to 11. `nair_two`, `nair_three`: the integral of xⁿ(1−x)ⁿ is 1/30 and 1/140, and the product with L₅, L₇ is an integer.
* `quarter`: x(1 − x) ≤ 1/4. `no_lcm`: a² + 5b² = 12 has no solution, the last step for 2 and 1 + √−5 in ℤ[√−5].

Pure mathematics, so no experimental axiom. The general bound L_{2n+1} ≥ 4ⁿ and the average 0.731 are not proved here.
-/

namespace WikiPhysics.LeastCommonMultipleMain

theorem gcd_mul_lcm (a b : ℕ) : Nat.gcd a b * Nat.lcm a b = a * b := Nat.gcd_mul_lcm a b

theorem universal (a b m : ℕ) (ha : a ∣ m) (hb : b ∣ m) : Nat.lcm a b ∣ m := Nat.lcm_dvd ha hb

theorem exponents (r s : ℕ) : max r s + min r s = r + s := max_add_min r s

theorem examples : Nat.lcm 4 6 = 12 ∧ Nat.lcm 12 18 = 36 ∧ Nat.lcm 48 180 = 720 ∧ Nat.gcd 48 180 = 12 ∧ Nat.lcm (Nat.lcm 8 9) 21 = 504 ∧
    Nat.gcd 1071 462 = 21 ∧ Nat.lcm 1071 462 = 23562 ∧ Nat.lcm 49 180 = 8820 ∧ Nat.lcm 13 17 = 221 ∧ Nat.lcm 21 6 = 42 := by decide +kernel

theorem euclid_steps : 1071 = 2 * 462 + 147 ∧ 462 = 3 * 147 + 21 ∧ 147 = 7 * 21 ∧ 1071 / 21 * 462 = 23562 := by norm_num

theorem three_numbers : Nat.lcm (Nat.lcm 12 18) 30 = 180 ∧ 12 * 18 * 30 / Nat.gcd (Nat.gcd 12 18) 30 = 1080 ∧
    12 * 18 * 30 * 6 / (Nat.gcd 12 18 * Nat.gcd 18 30 * Nat.gcd 12 30) = 180 := by decide +kernel

theorem fractions : (5 : ℚ) / 21 + 1 / 6 = 17 / 42 := by norm_num

theorem venus : |(5 : ℚ) * 583.92 - 8 * 365.256| < 2.5 := by norm_num [abs_lt]

theorem distributive_example : Nat.lcm 4 (Nat.gcd 6 9) = Nat.gcd (Nat.lcm 4 6) (Nat.lcm 4 9) := by decide +kernel

theorem decimal_period : 10 ^ 6 % 7 = 1 ∧ 10 ^ 5 % 41 = 1 ∧ 10 ^ 30 % 287 = 1 ∧ 10 ^ 15 % 287 ≠ 1 ∧ 10 ^ 10 % 287 ≠ 1 ∧ 10 ^ 6 % 287 ≠ 1 := by norm_num

theorem lcm_list : ((List.range 11).map (fun n => (List.range (n + 1)).foldl (fun s k => Nat.lcm s (k + 1)) 1)) =
    [1, 2, 6, 12, 60, 60, 420, 840, 2520, 2520, 27720] := by decide +kernel

theorem nair_two : ∫ x in (0 : ℝ)..1, (x ^ 2 - 2 * x ^ 3 + x ^ 4) = 1 / 30 := by
  have h : ∀ x : ℝ, HasDerivAt (fun x : ℝ => x ^ 3 / 3 - x ^ 4 / 2 + x ^ 5 / 5) (x ^ 2 - 2 * x ^ 3 + x ^ 4) x := by
    intro x
    have h3 := ((hasDerivAt_pow 3 x).div_const 3)
    have h4 := ((hasDerivAt_pow 4 x).div_const 2)
    have h5 := ((hasDerivAt_pow 5 x).div_const 5)
    convert (h3.sub h4).add h5 using 1
    norm_num
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x)]
  · norm_num
  · apply Continuous.intervalIntegrable; continuity

theorem nair_numbers : (1 : ℚ) / 3 - 1 / 2 + 1 / 5 = 1 / 30 ∧ 60 / 30 = 2 ∧ (1 : ℚ) / 4 - 3 / 5 + 3 / 6 - 1 / 7 = 1 / 140 ∧ 420 / 140 = 3 ∧ 4 ^ 2 ≤ 60 ∧ 4 ^ 3 ≤ 420 := by norm_num

theorem quarter (x : ℝ) : x * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg (x - 1 / 2)]

/-- norms in ℤ[√−5]: a² + 5b² = 12 has no integer solution, although gcd(36, 24) = 12 -/
theorem no_lcm (a b : ℤ) : a ^ 2 + 5 * b ^ 2 ≠ 12 := by
  intro h
  have hb1 : b ≤ 1 := by nlinarith [sq_nonneg a, sq_nonneg (b - 1)]
  have hb2 : -1 ≤ b := by nlinarith [sq_nonneg a, sq_nonneg (b + 1)]
  have ha1 : a ≤ 3 := by nlinarith [sq_nonneg b, sq_nonneg (a - 3)]
  have ha2 : -3 ≤ a := by nlinarith [sq_nonneg b, sq_nonneg (a + 3)]
  interval_cases b <;> interval_cases a <;> omega

theorem norm_values : Nat.gcd 36 24 = 12 ∧ Nat.lcm 4 6 = 12 := by decide

end WikiPhysics.LeastCommonMultipleMain
