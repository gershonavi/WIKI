import Mathlib

/-!
# Euler's constant — קבוע אוילר-מסקרוני

* `gamma_bounds`: 1/2 < γ < 2/3 for Mathlib's `Real.eulerMascheroniConstant`.
* `bump_positive`: 1/k − ln((k+1)/k) > 0 and `bump_small`: it is less than 1/k − 1/(k+1), for k ≥ 1.
* `telescope`: Σ_{k=1}^{n} (1/k − 1/(k+1)) = 1 − 1/(n+1) < 1.
* `harmonic_ten`: H₁₀ = 7381/2520, and `euler_maclaurin_ten`: H₁₀ − 1/20 + 1/1200 − 1/1200000 = 2.8798007540…
* `harmonic_four`, `divisor_average_10`: Σ_{k≤10} ⌊10/k⌋ = 27; `bcs_ratio`: 2·2/(2x/π) = 2π/x with x = e^γ.

Pure mathematics, so there is no experimental axiom. **Not proved here:** Mertens' theorem, the divisor asymptotics, the value 0.5772156649 beyond the
bounds above, and the statements about irrationality. The measured superconducting ratios (about 3.5 for aluminium and tin, 4.4 for lead) are textbook values
quoted from memory, without error bars.
-/

namespace WikiPhysics.EulerMascheroniConstant

noncomputable section

theorem gamma_bounds : (1 / 2 : ℝ) < Real.eulerMascheroniConstant ∧ Real.eulerMascheroniConstant < 2 / 3 :=
  ⟨Real.one_half_lt_eulerMascheroniConstant, Real.eulerMascheroniConstant_lt_two_thirds⟩

theorem bump_positive (k : ℝ) (hk : 0 < k) : 0 < 1 / k - Real.log ((k + 1) / k) := by
  have h1 : (k + 1) / k = 1 + 1 / k := by
    rw [add_div, div_self hk.ne']
  have h2 : 0 < 1 / k := by positivity
  have h3 : Real.log (1 + 1 / k) < 1 + 1 / k - 1 := Real.log_lt_sub_one_of_pos (by linarith) (by linarith)
  rw [h1]; linarith

theorem bump_small (k : ℝ) (hk : 0 < k) : 1 / k - Real.log ((k + 1) / k) < 1 / k - 1 / (k + 1) := by
  have hk1 : 0 < k + 1 := by linarith
  have h0 : 0 < k / (k + 1) := by positivity
  have hne : k / (k + 1) ≠ 1 := by
    intro h
    rw [div_eq_one_iff_eq hk1.ne'] at h
    linarith
  have h1 : Real.log (k / (k + 1)) < k / (k + 1) - 1 := Real.log_lt_sub_one_of_pos h0 hne
  have h2 : Real.log ((k + 1) / k) = -Real.log (k / (k + 1)) := by
    rw [← Real.log_inv, inv_div]
  have h3 : k / (k + 1) - 1 = -(1 / (k + 1)) := by
    first | (field_simp; done) | (field_simp; ring1)
  rw [h2]; linarith

theorem telescope (n : ℕ) : ∑ k ∈ Finset.range n, ((1 : ℝ) / (k + 1) - 1 / (k + 2)) = 1 - 1 / (n + 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem harmonic_ten : (1 + 1 / 2 + 1 / 3 + 1 / 4 + 1 / 5 + 1 / 6 + 1 / 7 + 1 / 8 + 1 / 9 + 1 / 10 : ℚ) = 7381 / 2520 := by norm_num

theorem harmonic_four : (1 + 1 / 2 + 1 / 3 + 1 / 4 : ℚ) = 25 / 12 := by norm_num

theorem euler_maclaurin_ten : |(7381 / 2520 - 1 / 20 + 1 / 1200 - 1 / 1200000 : ℚ) - 2.8798007539| < 0.0000000001 := by
  rw [abs_lt]; constructor <;> norm_num

theorem divisor_average_10 : ∑ k ∈ Finset.range 10, 10 / (k + 1) = 27 := by decide

/-- Σ_{k ≤ √n} counted twice minus the square: 2(L/2 + g) − 1 = L + 2g − 1 -/
theorem hyperbola_count (L g : ℝ) : 2 * (L / 2 + g) - 1 = L + 2 * g - 1 := by ring

theorem bcs_ratio (w s x : ℝ) (hw : w ≠ 0) (hs : s ≠ 0) (hx : x ≠ 0) : 2 * (2 * w * s) / (2 * x / Real.pi * w * s) = 2 * Real.pi / x := by
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  first | (field_simp; done) | (field_simp; ring1)

end

end WikiPhysics.EulerMascheroniConstant
