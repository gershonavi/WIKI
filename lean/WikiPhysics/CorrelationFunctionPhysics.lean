import WikiPhysics.Basic

/-!
# Correlation functions (פונקציית קורלציה)

* `three_partition`, `three_spins`: the eight states of a three-spin Ising chain, `a = e^K`, `b = e^{−K}`;
  `chain_ratio`: their ratio is the square of the one-bond average;
* `response`: with `t = (a − b)/(a + b)` the sum `1 + 2t + 2t² + … = (1 + t)/(1 − t)` equals `a/b = e^{2K}`;
* `yukawa_first`, `yukawa_second`: `w = r φ = exp(−r/ξ)` solves `w'' = w/ξ²`;
* `scale_free`: a power law only changes by a factor under magnification;
* `thermal_moment`: `∫ x² e^{−x} = Γ(3) = 2` and `Γ(2) = 1`, hence `g₂(0) = 2` for an exponential distribution.

Data (axiom): `g2`, thermal light from a warm vapour, 1.99 ± 0.01 (arXiv:1801.10555, published error).
`thermal_within_error_bar`: 2 lies in the bar; `laser_outside_error_bar`: 1 does not.

Not checked: the two-dimensional critical amplitude and exponent, Green–Kubo relations, Wick's theorem.
-/

namespace WikiPhysics.CorrelationFunctionPhysics

noncomputable section

open Real

/-- weights of +++, ++−, +−+, +−−, and the four mirror states -/
theorem three_partition (a b : ℝ) :
    a * a + a * b + b * b + b * a + (b * a + b * b + a * b + a * a) = 2 * (a + b) ^ 2 := by ring

theorem three_spins (a b : ℝ) :
    a * a - a * b + b * b - b * a + (-(b * a) + b * b - a * b + a * a) = 2 * (a - b) ^ 2 := by ring

theorem chain_ratio (a b : ℝ) (h : a + b ≠ 0) :
    (2 * (a - b) ^ 2) / (2 * (a + b) ^ 2) = ((a - b) / (a + b)) ^ 2 := by
  rw [div_pow, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]

theorem response (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (1 + (a - b) / (a + b)) / (1 - (a - b) / (a + b)) = a / b := by
  have h : a + b ≠ 0 := by positivity
  have h1 : 1 + (a - b) / (a + b) = 2 * a / (a + b) := by
    rw [eq_div_iff h, add_mul, div_mul_cancel₀ _ h]; ring
  have h2 : 1 - (a - b) / (a + b) = 2 * b / (a + b) := by
    rw [eq_div_iff h, sub_mul, div_mul_cancel₀ _ h]; ring
  rw [h1, h2, div_div_div_cancel_right₀ h, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]

theorem boltzmann (K : ℝ) : exp K / exp (-K) = exp (2 * K) := by
  rw [← exp_sub]; congr 1; ring

theorem yukawa_first (k r : ℝ) : HasDerivAt (fun r => exp (-k * r)) (-k * exp (-k * r)) r := by
  have h := ((hasDerivAt_id r).const_mul (-k)).exp
  convert h using 1
  simp
  ring

theorem yukawa_second (k r : ℝ) : HasDerivAt (fun r => -k * exp (-k * r)) (k ^ 2 * exp (-k * r)) r := by
  have h := (yukawa_first k r).const_mul (-k)
  convert h using 1
  ring

theorem scale_free (C b r p : ℝ) (hb : 0 < b) (hr : 0 < r) :
    C * (b * r) ^ p = b ^ p * (C * r ^ p) := by
  rw [Real.mul_rpow hb.le hr.le]; ring

theorem thermal_moment : Real.Gamma ((2 : ℕ) + 1) = 2 ∧ Real.Gamma ((1 : ℕ) + 1) = 1 := by
  constructor
  · rw [Real.Gamma_nat_eq_factorial]; norm_num [Nat.factorial]
  · rw [Real.Gamma_nat_eq_factorial]; norm_num [Nat.factorial]

axiom g2 : ℝ
axiom g2_bar : (pm 1.99 0.01).mem g2

theorem thermal_within_error_bar :
    (pm 1.99 0.01).mem (Real.Gamma ((2 : ℕ) + 1) / Real.Gamma ((1 : ℕ) + 1) ^ 2) := by
  rw [thermal_moment.1, thermal_moment.2]
  constructor
  · show (1.99 : ℝ) - 0.01 ≤ 2 / 1 ^ 2
    norm_num
  · show (2 : ℝ) / 1 ^ 2 ≤ 1.99 + 0.01
    norm_num

theorem laser_outside_error_bar : 1 < g2 := by
  have h : (1.99 : ℝ) - 0.01 ≤ g2 := g2_bar.1
  norm_num at h
  linarith

end

end WikiPhysics.CorrelationFunctionPhysics
