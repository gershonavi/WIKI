import Mathlib

/-!
# Root of unity — שורש יחידה

* `exp_primitive`: e^{2πi/n} is a primitive n-th root of unity; `count_primitive`: there are φ(n) primitive roots;
  `sum_zero`: 1 + z + … + z^{n−1} = 0 for a primitive root with n > 1; `cyclotomic_product`: xⁿ − 1 = ∏ Φ_d.
* `pentagon`: if 1 + x + x² + x³ + x⁴ = 0 then u = x + x⁴ satisfies u² + u − 1 = 0; `golden`: (√5 − 1)/2 is the positive solution.
* `phi_six`, `phi_twelve`: the factorisations behind Φ₆ and Φ₁₂.
* `filter_example`: C(6,0) + C(6,3) + C(6,6) = 22 = (64 + 1 + 1)/3.
* `dft_mod_17`, `inverse_dft_mod_17`: the multiplication of (1+2x)(3+x) through the fourth root of unity 4 in F₁₇.
* `ring_wave`: z^{j−1} + z^{j+1} = (z + z⁻¹) z^j, the eigenvalue equation of the ring; `benzene_energy`.
* `niven_step`: a rational number that is a root of a monic integer quadratic is an integer (the case used for 2cos θ is general; only
  this step is shown).

Pure mathematics, so no experimental axiom. **Not proved here:** irreducibility of Φ_n in the article's words, Gauss's formula for the
17-gon, the Kronecker–Weber theorem.
-/

namespace WikiPhysics.RootOfUnityMain

theorem exp_primitive (n : ℕ) (h : n ≠ 0) : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / n)) n :=
  Complex.isPrimitiveRoot_exp n h

theorem count_primitive (n : ℕ) : (primitiveRoots n ℂ).card = Nat.totient n := Complex.card_primitiveRoots n

theorem sum_zero (z : ℂ) (n : ℕ) (hz : IsPrimitiveRoot z n) (hn : 1 < n) : ∑ i ∈ Finset.range n, z ^ i = 0 :=
  hz.geom_sum_eq_zero hn

theorem cyclotomic_product (n : ℕ) (h : 0 < n) :
    ∏ d ∈ n.divisors, Polynomial.cyclotomic d ℤ = Polynomial.X ^ n - 1 := Polynomial.prod_cyclotomic_eq_X_pow_sub_one h ℤ

theorem power_is_root (z : ℂ) (n k : ℕ) (h : z ^ n = 1) : (z ^ k) ^ n = 1 := by
  rw [← pow_mul, mul_comm, pow_mul, h, one_pow]

theorem pentagon (x : ℂ) (h : 1 + x + x ^ 2 + x ^ 3 + x ^ 4 = 0) : (x + x ^ 4) ^ 2 + (x + x ^ 4) - 1 = 0 := by
  linear_combination (1 + (x - 1) * (2 + x ^ 3)) * h

theorem golden : ((Real.sqrt 5 - 1) / 2) ^ 2 + (Real.sqrt 5 - 1) / 2 - 1 = 0 := by
  have h : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  linear_combination h / 4

theorem cos_72_bounds : (0.309 : ℝ) < (Real.sqrt 5 - 1) / 4 ∧ (Real.sqrt 5 - 1) / 4 < (0.30903 : ℝ) := by
  have h1 : (2.236 : ℝ) < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h2 : Real.sqrt 5 < (2.2361 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> linarith

theorem phi_six (x : ℚ) : x ^ 6 - 1 = (x - 1) * (x + 1) * (x ^ 2 + x + 1) * (x ^ 2 - x + 1) := by ring

theorem phi_twelve (x : ℚ) : x ^ 12 - 1 = (x ^ 6 - 1) * (x ^ 2 + 1) * (x ^ 4 - x ^ 2 + 1) := by ring

theorem orders_twelve : (∑ d ∈ Nat.divisors 12, Nat.totient d) = 12 := Nat.sum_totient 12

theorem filter_example : Nat.choose 6 0 + Nat.choose 6 3 + Nat.choose 6 6 = 22 ∧ (64 + 1 + 1) / 3 = 22 := by decide

/-- values of 1 + 2x, of 3 + x and of the product 3 + 7x + 2x² at the four fourth roots of unity modulo 17 -/
theorem dft_mod_17 : (4 : ZMod 17) ^ 2 = -1 ∧
    ∀ x ∈ ({1, 4, 16, 13} : Finset (ZMod 17)), x ^ 4 = 1 ∧ (1 + 2 * x) * (3 + x) = 3 + 7 * x + 2 * x ^ 2 := by decide

/-- 13 is the inverse of 4 modulo 17, both as 1/n and as 1/ω -/
theorem inverse_dft_mod_17 :
    (13 : ZMod 17) * (12 + 12 + 15 + 7) = 3 ∧ (13 : ZMod 17) * (12 + 12 * 13 + 15 * 13 ^ 2 + 7 * 13 ^ 3) = 7 ∧
    (13 : ZMod 17) * (12 + 12 * 13 ^ 2 + 15 * 13 ^ 4 + 7 * 13 ^ 6) = 2 ∧
    (13 : ZMod 17) * (12 + 12 * 13 ^ 3 + 15 * 13 ^ 6 + 7 * 13 ^ 9) = 0 := by decide

theorem dft_four : (1 + 2 + 3 + 4 : ℂ) = 10 ∧ (1 + 2 * (-Complex.I) + 3 * (-1) + 4 * Complex.I : ℂ) = -2 + 2 * Complex.I := by
  constructor
  · norm_num
  · ring

theorem ring_wave (z : ℂ) (hz : z ≠ 0) (j : ℕ) : z ^ j + z ^ (j + 2) = (z + z⁻¹) * z ^ (j + 1) := by
  field_simp
  ring

theorem benzene_energy : 2 * (2 : ℤ) + 2 * 1 + 2 * 1 = 8 ∧ 8 - 3 * (2 : ℤ) = 2 := by norm_num

/-- a rational root of x² + b x + c with integers b, c is an integer -/
theorem niven_step (q : ℚ) (b k : ℤ) (h : q ^ 2 + b * q + k = 0) : ∃ m : ℤ, q = m := by
  have hi : IsIntegral ℤ q := by
    refine ⟨Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C k, by monicity!, ?_⟩
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
    simpa using h
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  exact ⟨m, by simpa using hm.symm⟩

end WikiPhysics.RootOfUnityMain
