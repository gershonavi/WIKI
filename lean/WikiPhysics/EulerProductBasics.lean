import Mathlib

/-!
# Euler product — מכפלת אוילר

* `zeta_product`: Π_p (1 − p^{−s})⁻¹ = ζ(s) for Re s > 1; `zeta_ne_zero` (both from Mathlib).
* `five_halves`: ζ(2)²/ζ(4) = 5/2.
* `partial_two`: the products over p ≤ 2, 3, 5, 7 at s = 2; `partial_chi`: 3/4 · 5/4 · 7/8 · 11/12 · 13/12.
* `local_mu_sq`, `local_lambda`, `local_two_omega`, `local_dedekind`: the identities between local factors.
* `log_bound`: −ln(1 − x) ≤ x + 2x² on [0, 1/2].
* `tau_relations`; `sums_of_squares_25`.

Pure mathematics, so there is no experimental axiom. **Not proved here:** Mertens' theorem, Dirichlet's theorem, the product of τ,
and the numerical constants of the table.
-/

namespace WikiPhysics.EulerProductBasics

theorem zeta_product (s : ℂ) (hs : 1 < s.re) : HasProd (fun p : Nat.Primes => (1 - (p : ℂ) ^ (-s))⁻¹) (riemannZeta s) :=
  riemannZeta_eulerProduct_hasProd hs

theorem zeta_ne_zero (s : ℂ) (hs : 1 < s.re) : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re hs.le

theorem five_halves : riemannZeta 2 ^ 2 / riemannZeta 4 = 5 / 2 := by
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [riemannZeta_two, riemannZeta_four]
  field_simp
  norm_num

theorem partial_two : (4 / 3 : ℚ) * (9 / 8) = 3 / 2 ∧ (4 / 3 : ℚ) * (9 / 8) * (25 / 24) = 25 / 16 ∧
    (4 / 3 : ℚ) * (9 / 8) * (25 / 24) * (49 / 48) = 1225 / 768 := by norm_num

theorem partial_two_bounds : (1.595 : ℝ) < 1225 / 768 ∧ (1225 : ℝ) / 768 < 1.5951 ∧ (0.969 : ℝ) < 1225 / 768 / 1.64494 := by norm_num

theorem partial_chi : (3 / 4 : ℚ) * (5 / 4) = 15 / 16 ∧ (3 / 4 : ℚ) * (5 / 4) * (7 / 8) = 105 / 128 ∧
    (3 / 4 : ℚ) * (5 / 4) * (7 / 8) * (11 / 12) = 385 / 512 ∧ (3 / 4 : ℚ) * (5 / 4) * (7 / 8) * (11 / 12) * (13 / 12) = 5005 / 6144 := by norm_num

theorem ramanujan_partial : (2.35 : ℝ) < 5 / 3 * (10 / 8) * (26 / 24) * (50 / 48) ∧ (5 : ℝ) / 3 * (10 / 8) * (26 / 24) * (50 / 48) < 2.352 := by norm_num

theorem local_mu_sq (x : ℝ) (h : x ≠ 1) : 1 + x = (1 - x ^ 2) / (1 - x) := by
  have h1 : 1 - x ≠ 0 := sub_ne_zero.mpr h.symm
  rw [eq_div_iff h1]; ring

theorem local_lambda (x : ℝ) (h : x ≠ 1) (h' : x ≠ -1) : 1 / (1 + x) = (1 - x) / (1 - x ^ 2) := by
  have h1 : 1 + x ≠ 0 := by intro h2; apply h'; linarith
  have h3 : 1 - x ≠ 0 := sub_ne_zero.mpr h.symm
  have h4 : 1 - x ^ 2 ≠ 0 := by
    have : 1 - x ^ 2 = (1 - x) * (1 + x) := by ring
    rw [this]; exact mul_ne_zero h3 h1
  rw [div_eq_div_iff h1 h4]; ring

/-- (1 + x)/(1 − x) = (1 − x²)/(1 − x)² -/
theorem local_two_omega (x : ℝ) (h : x ≠ 1) : (1 + x) / (1 - x) = (1 - x ^ 2) / (1 - x) ^ 2 := by
  have h1 : 1 - x ≠ 0 := sub_ne_zero.mpr h.symm
  rw [div_eq_div_iff h1 (pow_ne_zero 2 h1)]; ring

theorem local_dedekind (x : ℝ) : (1 - x) * (1 - x) = (1 - x) ^ 2 ∧ (1 - x) * (1 + x) = 1 - x ^ 2 := by constructor <;> ring

/-- −ln(1 − x) ≤ x/(1 − x) ≤ x + 2x², a weaker and simpler form of the bound used in the article -/
theorem log_bound (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : -Real.log (1 - x) ≤ x + 2 * x ^ 2 := by
  have hp : 0 < 1 - x := by linarith
  have h2 := Real.one_sub_inv_le_log_of_pos hp
  have h3 : (1 - x)⁻¹ ≤ 1 + x + 2 * x ^ 2 := by
    rw [inv_le_iff_one_le_mul₀ hp]
    nlinarith [mul_nonneg (mul_nonneg h0 h0) (by linarith : (0 : ℝ) ≤ 1 - 2 * x)]
  linarith

theorem tau_relations : (-24 : ℤ) ^ 2 - 2 ^ 11 = -1472 ∧ (-24 : ℤ) * 252 = -6048 := by norm_num

theorem sums_of_squares_25 : ((Finset.Icc (-5 : ℤ) 5 ×ˢ Finset.Icc (-5 : ℤ) 5).filter (fun v => v.1 ^ 2 + v.2 ^ 2 = 25)).card = 12 := by decide

theorem coprime_probability : (0.6079 : ℝ) < 6 / 3.141593 ^ 2 ∧ (6 : ℝ) / 3.141592 ^ 2 < 0.608 := by norm_num

end WikiPhysics.EulerProductBasics
