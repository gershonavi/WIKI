import Mathlib

/-!
# Dirichlet character — קרקטר דיריכלה

* `sum_over_residues`: Σ χ(a) = 0 for a non-trivial character (Mathlib). `values_are_roots`: χ(a)^φ(q) = 1 for units.
* `minus_one`: χ(−1) = ±1.
* The four characters modulo 5, as powers of i coded by exponents in ℤ/4: `mod5_multiplicative`, and `mod5_filter`: the filter for n ≡ 2.
* The four real characters modulo 8: `mod8_multiplicative`, `mod8_row_sums`, `mod8_filter`, `conductor_four`.
* `gauss_sum_five`: τ² = 5 for the quadratic character modulo 5. `partial_sums_101`: |Σ_{n≤N} (n/101)| ≤ 7 for all N.
* `leibniz_step`: 1/(1+x²) has antiderivative arctan and arctan 1 = π/4.

Pure mathematics, so no experimental axiom. **Not proved here:** L(1, χ) ≠ 0 and Dirichlet's theorem, the class number formula,
the Pólya–Vinogradov inequality. The prime counts of the article were computed numerically.
-/

namespace WikiPhysics.DirichletCharacterMain

theorem sum_over_residues (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (h : χ ≠ 1) : ∑ a : ZMod q, χ a = 0 :=
  MulChar.sum_eq_zero_of_ne_one h

theorem values_are_roots (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (a : (ZMod q)ˣ) : χ a ^ Nat.totient q = 1 := by
  rw [← map_pow, ← Units.val_pow_eq_pow_val, ZMod.pow_totient]
  simp

theorem minus_one (q : ℕ) (χ : DirichletCharacter ℂ q) : χ (-1) = 1 ∨ χ (-1) = -1 := by
  have h : χ (-1) * χ (-1) = 1 := by rw [← map_mul]; simp
  exact mul_self_eq_one_iff.mp h

/-! ### Modulo 5: χ_k(2^j) = i^{kj} -/

/-- discrete logarithm to the base 2 modulo 5 -/
def lg : ZMod 5 → ZMod 4 := fun a => if a = 2 then 1 else if a = 4 then 2 else if a = 3 then 3 else 0

theorem mod5_multiplicative : ∀ a b : ZMod 5, a ≠ 0 → b ≠ 0 → lg (a * b) = lg a + lg b := by decide

theorem mod5_logs : lg 1 = 0 ∧ lg 2 = 1 ∧ lg 3 = 3 ∧ lg 4 = 2 := by decide

/-- the filter for the class of 2: the sum over the four characters is 4 for n = 2 and 0 for n = 1, 3, 4 -/
theorem mod5_filter : (1 * 1 + (-Complex.I) * Complex.I + (-1) * (-1) + Complex.I * (-Complex.I) = (4 : ℂ)) ∧
    (1 * 1 + (-Complex.I) * (-Complex.I) + (-1) * (-1) + Complex.I * Complex.I = (0 : ℂ)) ∧
    (1 * 1 + (-Complex.I) * 1 + (-1) * 1 + Complex.I * 1 = (0 : ℂ)) ∧
    (1 * 1 + (-Complex.I) * (-1) + (-1) * 1 + Complex.I * (-1) = (0 : ℂ)) := by
  have h : Complex.I ^ 2 = -1 := Complex.I_sq
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (-2) * h
  · linear_combination 2 * h
  · ring
  · ring

/-! ### Modulo 8 -/

def c4 : ZMod 8 → ℤ := fun a => if a = 1 ∨ a = 5 then 1 else if a = 3 ∨ a = 7 then -1 else 0
def c8 : ZMod 8 → ℤ := fun a => if a = 1 ∨ a = 7 then 1 else if a = 3 ∨ a = 5 then -1 else 0
def c0 : ZMod 8 → ℤ := fun a => if a = 1 ∨ a = 3 ∨ a = 5 ∨ a = 7 then 1 else 0

theorem mod8_multiplicative : ∀ a b : ZMod 8, c4 (a * b) = c4 a * c4 b ∧ c8 (a * b) = c8 a * c8 b := by decide

theorem mod8_row_sums : ∑ a, c0 a = 4 ∧ ∑ a, c4 a = 0 ∧ ∑ a, c8 a = 0 ∧ ∑ a, c4 a * c8 a = 0 := by decide

theorem mod8_filter : ∀ n : ZMod 8, c0 3 * c0 n + c4 3 * c4 n + c8 3 * c8 n + (c4 3 * c8 3) * (c4 n * c8 n) = if n = 3 then 4 else 0 := by decide

/-- χ₄ modulo 8 depends only on the residue modulo 4 -/
theorem conductor_four : ∀ a : ZMod 8, c4 (a + 4) = c4 a := by decide

/-! ### Gauss sum and short sums -/

theorem gauss_sum_five (x : ℂ) (h : 1 + x + x ^ 2 + x ^ 3 + x ^ 4 = 0) : (x - x ^ 2 - x ^ 3 + x ^ 4) ^ 2 = 5 := by
  linear_combination ((1 + x + x ^ 2 + x ^ 3 + x ^ 4) - 2 - 4 * (1 + (x + x ^ 2) * (x - 1))) * h

/-- the quadratic character modulo 101, by Euler's criterion -/
def leg (n : ℕ) : ℤ := if n ^ 50 % 101 = 1 then 1 else if n ^ 50 % 101 = 100 then -1 else 0

theorem partial_sums_101 : ∀ N ∈ Finset.range 102, |∑ n ∈ Finset.range N, leg n| ≤ 7 := by decide +kernel

theorem leibniz_step (x : ℝ) : HasDerivAt Real.arctan (1 / (1 + x ^ 2)) x := Real.hasDerivAt_arctan x

theorem arctan_one : Real.arctan 1 = Real.pi / 4 := Real.arctan_one

theorem equal_shares : 19617 + 19665 + 19621 + 19593 + 2 = 78498 := by norm_num

end WikiPhysics.DirichletCharacterMain
