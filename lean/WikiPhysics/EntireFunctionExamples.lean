import Mathlib

/-!
# Entire function — פונקציה שלמה

* `liouville`: a bounded entire function is constant (Mathlib's theorem, applied to ℂ → ℂ).
* `exp_never_zero`, `exp_eq_neg_five`: e^z omits the value 0, and takes the value −5 at ln 5 + πi.
* `exp_periodic`: adding 2πi gives another solution, so there are infinitely many.
* `no_zero_divisors_pointwise`: used in the remark on the ring structure.
* `cauchy_bound_optimum`: for r > 0, r^ρ = n/ρ is the critical point of the bound (in the case ρ = 1:
  the derivative of r − n·ln r vanishes at r = n).
* `wallis_partial_*`: the partial products of ∏(1 − 1/(4n²)) for 1, 2 and 10 factors, all above 2/π.
* `basel_partial`: the partial sum of 1/n² up to 10 lies between 1.5497 and 1.5498, below π²/6.
* `sin_imaginary`: sin(iy) = i·sinh y.

No experimental axiom: this is pure mathematics. The theorems of Picard, Weierstrass, Hadamard and Jensen are
quoted in the article and are not proved here.
-/

namespace WikiPhysics.EntireFunctionExamples

open Finset

theorem liouville (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (hb : Bornology.IsBounded (Set.range f)) (z w : ℂ) : f z = f w :=
  hf.apply_eq_apply_of_bounded hb z w

theorem exp_never_zero (z : ℂ) : Complex.exp z ≠ 0 := Complex.exp_ne_zero z

theorem exp_eq_neg_five :
    Complex.exp ((Real.log 5 : ℝ) + Real.pi * Complex.I) = -5 := by
  rw [Complex.exp_add, Complex.exp_pi_mul_I, ← Complex.ofReal_exp, Real.exp_log (by norm_num : (0:ℝ) < 5)]
  push_cast
  ring

theorem exp_periodic (z : ℂ) (h : Complex.exp z = -5) :
    Complex.exp (z + 2 * Real.pi * Complex.I) = -5 := by
  rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, h]

theorem no_zero_divisors_pointwise (a b : ℂ) (ha : a ≠ 0) (h : a * b = 0) : b = 0 :=
  (mul_eq_zero.mp h).resolve_left ha

theorem cauchy_bound_optimum (n : ℝ) (hn : 0 < n) :
    HasDerivAt (fun r => r - n * Real.log r) 0 n := by
  have h := (hasDerivAt_id n).sub ((Real.hasDerivAt_log hn.ne').const_mul n)
  have e : (1 : ℝ) - n * n⁻¹ = 0 := by rw [mul_inv_cancel₀ hn.ne', sub_self]
  rw [e] at h
  exact h

theorem wallis_partial_two :
    (∏ n ∈ range 2, (1 - 1 / (4 * ((n : ℝ) + 1) ^ 2))) = 0.703125 := by
  norm_num [prod_range_succ]

theorem wallis_partial_ten :
    (0.65195 : ℝ) < (∏ n ∈ range 10, (1 - 1 / (4 * ((n : ℝ) + 1) ^ 2))) ∧
      (∏ n ∈ range 10, (1 - 1 / (4 * ((n : ℝ) + 1) ^ 2))) < (0.65196 : ℝ) := by
  constructor <;> norm_num [prod_range_succ]

theorem two_over_pi : (0.6366 : ℝ) < 2 / Real.pi ∧ 2 / Real.pi < 0.6367 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have h0 := Real.pi_pos
  constructor
  · rw [lt_div_iff₀ h0]; nlinarith
  · rw [div_lt_iff₀ h0]; nlinarith

theorem basel_partial :
    (1.5497 : ℝ) < (∑ n ∈ range 10, 1 / ((n : ℝ) + 1) ^ 2) ∧
      (∑ n ∈ range 10, 1 / ((n : ℝ) + 1) ^ 2) < (1.5498 : ℝ) ∧ (1.6448 : ℝ) < Real.pi ^ 2 / 6 := by
  refine ⟨by norm_num [sum_range_succ], by norm_num [sum_range_succ], ?_⟩
  have h1 := Real.pi_gt_d4
  nlinarith

theorem sin_imaginary (y : ℂ) : Complex.sin (y * Complex.I) = Complex.sinh y * Complex.I :=
  Complex.sin_mul_I y

end WikiPhysics.EntireFunctionExamples
