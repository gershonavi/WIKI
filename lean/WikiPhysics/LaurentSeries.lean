import Mathlib

/-!
# Laurent series — טור לורן

* `partial_fractions`; `inner_series`: 1/(z−2) = −Σ (z/2)ⁿ/2 for |z| < 2; `outer_series`: 1/(z−1) = Σ (1/z)^{n+1} for |z| > 1; `middle_annulus` puts them together
  for 1 < |z| < 2.
* `only_minus_one_survives`: ∮ (z−c)ⁿ dz = 0 for n ≠ −1 and ∮ (z−c)⁻¹ dz = 2πi (Mathlib's circle integrals), the key of uniqueness.
* `value_at_three_halves`; `residue_example`; `cosecant_coefficient`; `formal_inverse`: (t² − t³)(1 + t + … + tⁿ) = t² − t^{n+3}.

Pure mathematics; no experimental axiom. **Not checked:** the general existence theorem, Picard's theorem, the real integral 2π/3 itself (only the algebra of its residue).
-/

namespace WikiPhysics.LaurentSeries

noncomputable section

theorem partial_fractions (z : ℂ) (h1 : z - 1 ≠ 0) (h2 : z - 2 ≠ 0) : 1 / ((z - 1) * (z - 2)) = 1 / (z - 2) - 1 / (z - 1) := by
  rw [div_sub_div _ _ h2 h1, div_eq_div_iff (mul_ne_zero h1 h2) (mul_ne_zero h2 h1)]
  ring

theorem inner_series (z : ℂ) (h : ‖z‖ < 2) : HasSum (fun n : ℕ => -((z / 2) ^ n / 2)) (1 / (z - 2)) := by
  have h1 : ‖z / 2‖ < 1 := by
    rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]; linarith
  have h2 : z - 2 ≠ 0 := by
    intro h0
    have h3 : z = 2 := by linear_combination h0
    rw [h3] at h; norm_num at h
  have h4 := (hasSum_geometric_of_norm_lt_one h1).mul_left (-(1 / 2 : ℂ))
  have e : 1 / (z - 2) = -(1 / 2 : ℂ) * (1 - z / 2)⁻¹ := by
    rw [show (1 - z / 2 : ℂ) = -(z - 2) / 2 by ring]
    first | (field_simp; done) | (field_simp; ring1)
  rw [e]
  convert h4 using 1
  funext n; ring

theorem outer_series (z : ℂ) (h : 1 < ‖z‖) : HasSum (fun n : ℕ => (1 / z) ^ (n + 1)) (1 / (z - 1)) := by
  have hz : z ≠ 0 := by
    intro h0; rw [h0, norm_zero] at h; linarith
  have h1 : ‖1 / z‖ < 1 := by
    rw [norm_div, norm_one]; exact (div_lt_one (by linarith)).mpr h
  have h2 : z - 1 ≠ 0 := by
    intro h0
    have h3 : z = 1 := by linear_combination h0
    rw [h3] at h; norm_num at h
  have h4 := (hasSum_geometric_of_norm_lt_one h1).mul_left (1 / z)
  have e : 1 / (z - 1) = 1 / z * (1 - 1 / z)⁻¹ := by
    have h5 : (1 - 1 / z : ℂ) = (z - 1) / z := by
      first | (field_simp; done) | (field_simp; ring1)
    rw [h5]
    first | (field_simp; done) | (field_simp; ring1)
  rw [e]
  convert h4 using 1
  funext n; ring

theorem middle_annulus (z : ℂ) (h1 : 1 < ‖z‖) (h2 : ‖z‖ < 2) :
    HasSum (fun n : ℕ => -((z / 2) ^ n / 2) - (1 / z) ^ (n + 1)) (1 / (z - 2) - 1 / (z - 1)) :=
  (inner_series z h2).sub (outer_series z h1)

theorem only_minus_one_survives (c : ℂ) (R : ℝ) (hR : R ≠ 0) :
    (∮ z in C(c, R), (z - c)⁻¹) = 2 * Real.pi * Complex.I ∧ ∀ n : ℤ, n ≠ -1 → (∮ z in C(c, R), (z - c) ^ n) = 0 :=
  ⟨circleIntegral.integral_sub_center_inv c hR, fun _ hn => circleIntegral.integral_sub_zpow_of_ne hn c c R⟩

theorem value_at_three_halves : (1 / ((1.5 - 1) * (1.5 - 2)) : ℚ) = -4 ∧ (-((2 / 3) / (1 - 2 / 3)) - 1 / 2 * (1 / (1 - 3 / 4)) : ℚ) = -4 := by norm_num

theorem residue_example : (1 / 2 * (1 / (1 / 2 - 2)) : ℚ) = -(1 / 3) := by norm_num

theorem cosecant_coefficient : (1 / 6 * (1 / 6) - 1 / 120 : ℚ) = 7 / 360 := by norm_num

theorem formal_inverse {K : Type*} [Field K] (t : K) (n : ℕ) :
    (t ^ 2 - t ^ 3) * ∑ i ∈ Finset.range (n + 1), t ^ i = t ^ 2 - t ^ (n + 3) := by
  have h := mul_neg_geom_sum t (n + 1)
  calc (t ^ 2 - t ^ 3) * ∑ i ∈ Finset.range (n + 1), t ^ i = t ^ 2 * ((1 - t) * ∑ i ∈ Finset.range (n + 1), t ^ i) := by ring
    _ = t ^ 2 - t ^ (n + 3) := by rw [h]; ring

end

end WikiPhysics.LaurentSeries
