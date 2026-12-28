import Mathlib

/-!
# Local field — שדה מקומי

* `geometric`: 4 (1 + 5 + … + 5ⁿ) = 5ⁿ⁺¹ − 1.
* `sqrt_minus_one`: 2, 7, 57, 182, 2057, 14557 square to −1 modulo rising powers of 5; `hensel_step`: the next digit is unique.
* `two_not_square`, `odd_squares_mod_eight`, `teichmuller`.
* `abs_fifty`: |50|₅ = 1/25 with Mathlib's padicNorm.
* `unit_filtration`: (1 + a π)(1 + b π) = 1 + (a + b) π + a b π².
* `shell_sum`, `integral_example`: Σ (1 − 1/q) q^{−k} q^{−k s} for q = 5, s = 1 equals 5/6.
* `legendre_1000`, `serre_mass`, `product_formula`.
* `no_solution`: 2x² + 5y² = z² has only the zero solution in integers.

Pure mathematics, so there is no experimental axiom. **Not proved here:** the classification of local fields, Ostrowski's theorem,
the Hasse principle and Serre's mass formula in general.
-/

namespace WikiPhysics.LocalFieldBasics

open Finset

theorem geometric (n : ℕ) : 4 * ∑ k ∈ range (n + 1), (5 : ℤ) ^ k = 5 ^ (n + 1) - 1 := by
  induction n with
  | zero => simp
  | succ m ih => rw [sum_range_succ, mul_add, ih]; ring

theorem sqrt_minus_one : (2 : ℤ) ^ 2 + 1 = 1 * 5 ∧ (7 : ℤ) ^ 2 + 1 = 2 * 5 ^ 2 ∧ (57 : ℤ) ^ 2 + 1 = 26 * 5 ^ 3 ∧
    (182 : ℤ) ^ 2 + 1 = 53 * 5 ^ 4 ∧ (2057 : ℤ) ^ 2 + 1 = 1354 * 5 ^ 5 ∧ (14557 : ℤ) ^ 2 + 1 = 13562 * 5 ^ 6 := by norm_num

theorem hensel_step : ∀ t : ZMod 5, 1 + 4 * t = 0 ↔ t = 1 := by decide

theorem hensel_step_two : ∀ t : ZMod 5, 2 + 14 * t = 0 ↔ t = 2 := by decide

theorem two_not_square : ∀ x : ZMod 5, x ^ 2 ≠ 2 := by decide

theorem odd_squares_mod_eight : ∀ x : ZMod 8, IsUnit x → x ^ 2 = 1 := by decide

theorem teichmuller : (2 : ℤ) ^ 5 = 7 + 25 * 1 ∧ (7 : ℤ) ^ 5 = 57 + 125 * 134 := by norm_num

theorem abs_fifty : padicNorm 5 50 = 1 / 25 := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have h5 : padicNorm 5 ((5 : ℕ) : ℚ) = ((5 : ℕ) : ℚ)⁻¹ := padicNorm.padicNorm_p (by norm_num)
  have h2 : padicNorm 5 ((2 : ℕ) : ℚ) = 1 := by
    rw [padicNorm.nat_eq_one_iff]; norm_num
  have h : (50 : ℚ) = ((5 : ℕ) : ℚ) * ((5 : ℕ) : ℚ) * ((2 : ℕ) : ℚ) := by norm_num
  rw [h, padicNorm.mul, padicNorm.mul, h5, h2]; norm_num

theorem unit_filtration (a b p : ℤ) : (1 + a * p) * (1 + b * p) = 1 + (a + b) * p + a * b * p ^ 2 := by ring

theorem shell_sum (n : ℕ) : (4 / 5 : ℝ) * ∑ k ∈ range n, (1 / 25 : ℝ) ^ k = 5 / 6 * (1 - (1 / 25) ^ n) := by
  induction n with
  | zero => simp
  | succ m ih => rw [sum_range_succ, mul_add, ih]; ring

theorem integral_example : (1 - 1 / 5 : ℚ) / (1 - 1 / 25) = 5 / 6 := by norm_num

theorem legendre_1000 : 1000 / 5 + 1000 / 25 + 1000 / 125 + 1000 / 625 = 249 := by norm_num

theorem serre_mass : (2 : ℚ) * (1 / 2) = 1 ∧ (2 : ℚ) * (1 / 2 * (1 / 2)) + 4 * (1 / 2 * (1 / 4)) = 1 := by norm_num

theorem product_formula : (12 / 5 : ℚ) * (1 / 4) * (1 / 3) * 5 = 1 := by norm_num

theorem mod_five_zero : ∀ x z : ZMod 5, 2 * x ^ 2 = z ^ 2 → x = 0 ∧ z = 0 := by decide

/-- infinite descent on |x| + |y| + |z| -/
theorem no_solution_aux (n : ℕ) : ∀ x y z : ℤ, x.natAbs + y.natAbs + z.natAbs ≤ n → 2 * x ^ 2 + 5 * y ^ 2 = z ^ 2 → x = 0 ∧ y = 0 ∧ z = 0 := by
  induction n with
  | zero => intro x y z h _; omega
  | succ m ih =>
    intro x y z h e
    have e5 : (2 : ZMod 5) * (x : ZMod 5) ^ 2 = (z : ZMod 5) ^ 2 := by
      have h1 := congrArg (fun t : ℤ => (t : ZMod 5)) e
      push_cast at h1
      have h50 : (5 : ZMod 5) = 0 := by decide
      rw [h50, zero_mul, add_zero] at h1
      exact h1
    obtain ⟨hx, hz⟩ := mod_five_zero _ _ e5
    have hx' : (5 : ℤ) ∣ x := (ZMod.intCast_zmod_eq_zero_iff_dvd x 5).mp hx
    have hz' : (5 : ℤ) ∣ z := (ZMod.intCast_zmod_eq_zero_iff_dvd z 5).mp hz
    obtain ⟨a, rfl⟩ := hx'
    obtain ⟨c, rfl⟩ := hz'
    have e2 : y ^ 2 = 5 * (c ^ 2 - 2 * a ^ 2) := by linarith
    have hy2 : (5 : ℤ) ∣ y ^ 2 := ⟨_, e2⟩
    have hy' : (5 : ℤ) ∣ y := Int.Prime.dvd_pow' (by norm_num) hy2
    obtain ⟨b, rfl⟩ := hy'
    have e3 : 2 * a ^ 2 + 5 * b ^ 2 = c ^ 2 := by linarith
    by_cases h0 : a = 0 ∧ b = 0 ∧ c = 0
    · obtain ⟨rfl, rfl, rfl⟩ := h0; simp
    · have h4 : a.natAbs + b.natAbs + c.natAbs ≤ m := by omega
      exact absurd (ih a b c h4 e3) h0

theorem no_solution (x y z : ℤ) (h : 2 * x ^ 2 + 5 * y ^ 2 = z ^ 2) : x = 0 ∧ y = 0 ∧ z = 0 :=
  no_solution_aux _ x y z le_rfl h

end WikiPhysics.LocalFieldBasics
