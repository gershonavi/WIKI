import WikiPhysics.Basic

/-!
# Functional integration

Checks for the Hebrew article "אינטגרציה פונקציונלית":

* the one-dimensional Gaussian integral `∫ exp(-x²/2) dx = √(2π)` (Mathlib's `integral_gaussian`),
  the building block of every Gaussian functional integral;
* completing the square: `-½ k x² + j x = -½ k (x - j/k)² + j²/(2k)`, which gives the generating
  function `exp(j²/(2k))` and the two-point function `1/k`; with the source inside the `-½`
  bracket (as some texts write it) the result would instead be `exp(j²/(8k))`;
* composing Gaussian steps (Chapman–Kolmogorov): the convolution exponent identity for variances
  `σ₁² + σ₂²`;
* harmonic oscillator: `1/(2 sinh(x/2)) = e^{-x/2}/(1 - e^{-x})`, the geometric series of the
  levels `(n + ½)ħω`; the lattice angle `cosh θ = 1 + ε²/2` tends to `ε`.
-/

namespace WikiPhysics.FunctionalIntegration

open WikiPhysics

/-- `∫ exp(-x²/2) = √(2π)`. -/
theorem gaussian_integral :
    ∫ x : ℝ, Real.exp (-(1 / 2) * x ^ 2) = Real.sqrt (2 * Real.pi) := by
  rw [integral_gaussian]
  congr 1
  ring

/-- Completing the square. -/
theorem complete_square (k j x : ℝ) (hk : k ≠ 0) :
    -(1 / 2) * k * x ^ 2 + j * x = -(1 / 2) * k * (x - j / k) ^ 2 + j ^ 2 / (2 * k) := by
  field_simp <;> ring

/-- With the source written inside the bracket, `-½(k x² + j x)`, the completed square leaves
`j²/(8k)` instead of `j²/(2k)`. -/
theorem source_inside (k j x : ℝ) (hk : k ≠ 0) :
    -(1 / 2) * (k * x ^ 2 + j * x) = -(1 / 2) * k * (x + j / (2 * k)) ^ 2 + j ^ 2 / (8 * k) := by
  field_simp <;> ring

/-- Second derivative of the generating function `exp(j²/(2k))` at `j = 0` is `1/k`
(the propagator): derivative of `j/k · exp(j²/(2k))`. -/
theorem propagator (k : ℝ) (hk : k ≠ 0) :
    HasDerivAt (fun j => j / k * Real.exp (j ^ 2 / (2 * k))) (1 / k) 0 := by
  have h1 : HasDerivAt (fun j : ℝ => j / k) (1 / k) 0 := (hasDerivAt_id' 0).div_const k
  have h2 : HasDerivAt (fun j : ℝ => j ^ 2 / (2 * k)) (2 * 0 / (2 * k)) 0 := by
    have := (hasDerivAt_pow 2 (0 : ℝ)).div_const (2 * k)
    simpa using this
  have h3 := h1.mul ((Real.hasDerivAt_exp _).comp 0 h2)
  convert h3 using 1
  simp

/-- Chapman–Kolmogorov for Gaussians: the exponent of the product of two Gaussian kernels,
minimized over the intermediate point `y`, is that of one Gaussian with variance `a + b`
(here `-(x-y)²/(2a) - y²/(2b)` at `y = b x/(a+b)`). -/
theorem chapman_kolmogorov (a b x : ℝ) (ha : 0 < a) (hb : 0 < b) :
    -(x - b * x / (a + b)) ^ 2 / (2 * a) - (b * x / (a + b)) ^ 2 / (2 * b) = -x ^ 2 / (2 * (a + b)) := by
  have hab : a + b ≠ 0 := by positivity
  have ha' : a ≠ 0 := ha.ne'
  have hb' : b ≠ 0 := hb.ne'
  field_simp <;> ring

/-- Oscillator partition function as a geometric series. -/
theorem oscillator (x : ℝ) (hx : 0 < x) :
    1 / (2 * Real.sinh (x / 2)) = Real.exp (-(x / 2)) / (1 - Real.exp (-x)) := by
  have hu : 0 < Real.exp (-(x / 2)) := Real.exp_pos _
  have hlt : Real.exp (-(x / 2)) < 1 := by
    have := Real.exp_lt_exp.mpr (show -(x / 2) < 0 by linarith)
    rwa [Real.exp_zero] at this
  have e1 : Real.exp (x / 2) = (Real.exp (-(x / 2)))⁻¹ := by rw [Real.exp_neg, inv_inv]
  have e2 : Real.exp (-x) = Real.exp (-(x / 2)) ^ 2 := by
    rw [sq, ← Real.exp_add]; ring_nf
  rw [Real.sinh_eq, e1, e2]
  set u := Real.exp (-(x / 2)) with hu_def
  have hu0 : u ≠ 0 := hu.ne'
  have h1 : 1 - u ^ 2 ≠ 0 := by nlinarith
  have key : u * (u⁻¹ - u) = 1 - u ^ 2 := by rw [mul_sub, mul_inv_cancel₀ hu0]; ring
  have h2 : u⁻¹ - u ≠ 0 := by
    intro h
    rw [h, mul_zero] at key
    exact h1 key.symm
  rw [show 2 * ((u⁻¹ - u) / 2) = u⁻¹ - u by ring, div_eq_div_iff h2 h1, key]
  ring

/-- Lattice: `cosh θ = 1 + ε²/2`; since `cosh θ = 1 + 2 sinh²(θ/2) ≥ 1 + θ²/2`, the lattice
angle satisfies `θ ≤ ε` (and `θ → ε` as `ε → 0`). -/
theorem lattice_angle (θ ε : ℝ) (hθ : 0 ≤ θ) (hε : 0 ≤ ε) (h : Real.cosh θ = 1 + ε ^ 2 / 2) :
    θ ≤ ε := by
  have hy : Real.cosh θ = 1 + 2 * Real.sinh (θ / 2) ^ 2 := by
    have h1 := Real.cosh_two_mul (θ / 2)
    have h2 := Real.cosh_sq (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h1
    linarith
  have hs : θ / 2 ≤ Real.sinh (θ / 2) := Real.self_le_sinh_iff.mpr (by linarith)
  have hs2 : (θ / 2) ^ 2 ≤ Real.sinh (θ / 2) ^ 2 := pow_le_pow_left₀ (by linarith) hs 2
  have hsq : θ ^ 2 ≤ ε ^ 2 := by nlinarith
  by_contra hc
  push_neg at hc
  nlinarith

end WikiPhysics.FunctionalIntegration
