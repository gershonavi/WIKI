import WikiPhysics.Basic

/-!
# Stability theory — תורת היציבות

Checks of the derivations and worked examples in the article.

* `contraction_iterate`: if |f x − a| ≤ k |x − a| for all x, then the n-th iterate satisfies
  |fⁿ x − a| ≤ kⁿ |x − a| (the mechanism behind the criterion |f′(a)| < 1).
* Logistic map f(x) = r x (1 − x): `logistic_fixed` (x* = 1 − 1/r is fixed), `logistic_slope`
  (f′(x*) = 2 − r), the iterates from 0.5 at r = 2.5 (0.625, 0.5859375) and the exact error recursion
  e′ = (2 − r) e − r e².
* `char_poly_2x2`: λ² − (a + d) λ + (ad − bc) = det(A − λI) for a 2×2 matrix; `damped_osc`: for
  x'' + 2γx' + ω₀²x = 0 with ω₀ = 2, γ = 0.5 the eigenvalues −0.5 ± i√3.75 satisfy λ² + λ + 4 = 0
  (checked on real and imaginary parts).
* `pendulum_saddle`: λ² + 0.5 λ − 9.81 = 0 has roots −0.25 ± √9.8725, one positive (2.89…) and one
  negative (−3.39…).
* `hurwitz_boundary`: if s = iω (ω ≠ 0) is a root of s³ + a₂s² + a₁s + a₀ then ω² = a₁ and
  a₀ = a₁a₂ — the boundary of the Routh–Hurwitz region; `cube_example`: (s + 1)³ = s³ + 3s² + 3s + 1
  and 3·3 > 1; `unstable_example`: for s³ + s² + s + 2 the Hurwitz inequality a₂a₁ > a₀ fails.
* `energy_decay`: for the damped oscillator dE/dt = −2γv² with E = v²/2 + ω₀²x²/2;
  `cubic_lyapunov`: for x' = −x³, V = x²/2 gives V′ = −x⁴ ≤ 0.

No experimental axiom: the article is mathematical; the pendulum value g/L = 9.81 s⁻² is an
illustrative input.
-/

namespace WikiPhysics.StabilityTheory

theorem contraction_iterate (f : ℝ → ℝ) (a k : ℝ) (hk : 0 ≤ k)
    (hf : ∀ x, |f x - a| ≤ k * |x - a|) (x : ℝ) :
    ∀ n : ℕ, |f^[n] x - a| ≤ k ^ n * |x - a| := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    calc |f (f^[n] x) - a| ≤ k * |f^[n] x - a| := hf _
      _ ≤ k * (k ^ n * |x - a|) := mul_le_mul_of_nonneg_left ih hk
      _ = k ^ (n + 1) * |x - a| := by ring

noncomputable def logistic (r x : ℝ) : ℝ := r * x * (1 - x)

theorem logistic_fixed (r : ℝ) (hr : r ≠ 0) : logistic r (1 - 1 / r) = 1 - 1 / r := by
  unfold logistic
  first | (field_simp; ring) | field_simp

/-- f′(x) = r(1 − 2x); at x* = 1 − 1/r this is 2 − r. -/
theorem logistic_slope (r : ℝ) (hr : r ≠ 0) : r * (1 - 2 * (1 - 1 / r)) = 2 - r := by
  first | (field_simp; ring) | field_simp

theorem logistic_iterates :
    logistic 2.5 0.5 = 0.625 ∧ logistic 2.5 0.625 = 0.5859375 := by
  unfold logistic; constructor <;> norm_num

/-- Exact error recursion around x* = 1 − 1/r: e′ = (2 − r) e − r e². -/
theorem logistic_error (r e : ℝ) (hr : r ≠ 0) :
    logistic r (1 - 1 / r + e) - (1 - 1 / r) = (2 - r) * e - r * e ^ 2 := by
  unfold logistic
  first | (field_simp; ring) | field_simp

theorem char_poly_2x2 (a b c d l : ℝ) :
    (a - l) * (d - l) - b * c = l ^ 2 - (a + d) * l + (a * d - b * c) := by ring

/-- λ = −0.5 + i y with y² = 3.75 solves λ² + λ + 4 = 0 (real and imaginary parts). -/
theorem damped_osc (y : ℝ) (hy : y ^ 2 = 3.75) :
    ((-0.5 : ℝ) ^ 2 - y ^ 2) + (-0.5) + 4 = 0 ∧ 2 * (-0.5 : ℝ) * y + y = 0 := by
  constructor
  · rw [hy]; norm_num
  · ring

theorem pendulum_saddle :
    let s := Real.sqrt 9.8725
    (-0.25 + s) ^ 2 + 0.5 * (-0.25 + s) - 9.81 = 0 ∧
      (-0.25 - s) ^ 2 + 0.5 * (-0.25 - s) - 9.81 = 0 ∧
      (2.89 : ℝ) < -0.25 + s ∧ -0.25 - s < (-3.39 : ℝ) := by
  intro s
  have hs : s ^ 2 = 9.8725 := Real.sq_sqrt (by norm_num)
  have l : (3.14 : ℝ) < s := by
    show (3.14 : ℝ) < Real.sqrt 9.8725
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  refine ⟨by nlinarith [hs], by nlinarith [hs], by linarith, by linarith⟩

/-- Purely imaginary root iω of s³ + a₂s² + a₁s + a₀: real part a₀ − a₂ω² = 0, imaginary part
a₁ω − ω³ = 0. With ω ≠ 0 this forces ω² = a₁ and a₀ = a₁a₂. -/
theorem hurwitz_boundary (a0 a1 a2 w : ℝ) (hw : w ≠ 0)
    (hre : a0 - a2 * w ^ 2 = 0) (him : a1 * w - w ^ 3 = 0) :
    w ^ 2 = a1 ∧ a0 = a1 * a2 := by
  have h1 : w * (a1 - w ^ 2) = 0 := by linarith [him]
  have h2 : a1 - w ^ 2 = 0 := by
    rcases mul_eq_zero.mp h1 with h | h
    · exact absurd h hw
    · exact h
  have hw2 : w ^ 2 = a1 := by linarith
  refine ⟨hw2, ?_⟩
  rw [hw2] at hre; linarith

theorem cube_example (s : ℝ) : (s + 1) ^ 3 = s ^ 3 + 3 * s ^ 2 + 3 * s + 1 ∧ (3 : ℝ) * 3 > 1 := by
  constructor
  · ring
  · norm_num

theorem unstable_example : ¬ ((1 : ℝ) * 1 > 2) := by norm_num

theorem energy_decay (x v γ w0 : ℝ) :
    v * (-2 * γ * v - w0 ^ 2 * x) + w0 ^ 2 * x * v = -2 * γ * v ^ 2 := by ring

theorem cubic_lyapunov (x : ℝ) : x * (-x ^ 3) = -x ^ 4 ∧ -x ^ 4 ≤ 0 := by
  constructor
  · ring
  · have : 0 ≤ x ^ 4 := by positivity
    linarith

end WikiPhysics.StabilityTheory
