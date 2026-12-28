import Mathlib

/-!
# London equations — משוואות לונדון

* `exponential_solution`: B₀ e^{−x/λ} satisfies B'' = B/λ², through its first two derivatives.
* `uniform_field_impossible`: a uniform field solving the equation must vanish.
* `current_from_field`: with p = mv − eA = 0 the current −n e v equals −(n e²/m) A.
* `lead_depth`: λ² for n = 1.3e29 m⁻³ lies between 14.7² and 14.8² nm².
* `niobium_depth`: λ for n = 5.56e28 m⁻³ lies between 22 and 23 nm.
* `free_electron_estimate_excluded`: that estimate is outside the measured interval for niobium.
* `two_fluid`: 1 − 0.9⁴ = 0.3439, and the depth grows by a factor between 1.70 and 1.71.
* `flux_quantum`: h/(2e) lies between 2.067e-15 and 2.068e-15 Wb.
* `london_moment`: 2mΩ/e at 1000 rad/s.

Experimental axiom: penetration depth of niobium 47 ± 5 nm (Maxfield & McLean 1965, published bar,
quoted from memory). The simple London value is excluded by it: effective mass and non-local
(Pippard) corrections are not included in the formula.
-/

namespace WikiPhysics.LondonEquations

noncomputable section

theorem exponential_solution (B0 k x : ℝ) :
    HasDerivAt (fun x => B0 * Real.exp (-k * x)) (-k * (B0 * Real.exp (-k * x))) x ∧
    HasDerivAt (fun x => -k * (B0 * Real.exp (-k * x))) (k ^ 2 * (B0 * Real.exp (-k * x))) x := by
  have h1 : HasDerivAt (fun x : ℝ => -k * x) (-k) x := by
    simpa using (hasDerivAt_id x).const_mul (-k)
  have h2 : HasDerivAt (fun x => B0 * Real.exp (-k * x)) (-k * (B0 * Real.exp (-k * x))) x :=
    ((h1.exp).const_mul B0).congr_deriv (by ring)
  exact ⟨h2, (h2.const_mul (-k)).congr_deriv (by ring)⟩

/-- a uniform field has zero Laplacian, so 0 = B/λ² -/
theorem uniform_field_impossible (B lam : ℝ) (hl : lam ≠ 0) (h : (0 : ℝ) = B / lam ^ 2) : B = 0 := by
  have := (div_eq_zero_iff.mp h.symm)
  rcases this with h1 | h1
  · exact h1
  · exact absurd h1 (pow_ne_zero 2 hl)

theorem current_from_field (m e n A v : ℝ) (hm : m ≠ 0) (h : m * v - e * A = 0) :
    -n * e * v = -(n * e ^ 2 / m) * A := by
  have hv : v = e * A / m := by rw [eq_div_iff hm]; linarith
  rw [hv]; ring

/-- λ² in m² for density n in m⁻³ -/
def lamSq (n : ℝ) : ℝ := 9.10938e-31 / (1.256637e-6 * n * (1.602177e-19) ^ 2)

theorem lead_depth : (14.7e-9 : ℝ) ^ 2 < lamSq 1.3e29 ∧ lamSq 1.3e29 < (14.8e-9 : ℝ) ^ 2 := by
  unfold lamSq; constructor <;> norm_num

theorem niobium_depth_sq : (22e-9 : ℝ) ^ 2 < lamSq 5.56e28 ∧ lamSq 5.56e28 < (23e-9 : ℝ) ^ 2 := by
  unfold lamSq; constructor <;> norm_num

axiom lamNb : ℝ
/-- measured penetration depth of niobium at T → 0, metres: 47 ± 5 nm -/
axiom lamNb_bar : |lamNb - 47e-9| ≤ 5e-9

/-- the free-electron value, √(lamSq 5.56e28), is smaller than anything the bar allows -/
theorem free_electron_estimate_excluded : √(lamSq 5.56e28) < lamNb := by
  have h1 : √(lamSq 5.56e28) < 23e-9 := by
    rw [Real.sqrt_lt' (by norm_num)]; exact niobium_depth_sq.2
  have h2 := (abs_le.mp lamNb_bar).1
  have h3 : (42e-9 : ℝ) ≤ lamNb := by
    have : (42e-9 : ℝ) = 47e-9 - 5e-9 := by norm_num
    linarith
  have h4 : (23e-9 : ℝ) < 42e-9 := by norm_num
  linarith

theorem two_fluid : (1 : ℝ) - 0.9 ^ 4 = 0.3439 ∧ (1.70 : ℝ) ^ 2 * 0.3439 < 1 ∧
    (1 : ℝ) < 1.71 ^ 2 * 0.3439 := by refine ⟨?_, ?_, ?_⟩ <;> norm_num

theorem flux_quantum : (2.067e-15 : ℝ) < 6.62607015e-34 / (2 * 1.602176634e-19) ∧
    6.62607015e-34 / (2 * 1.602176634e-19) < (2.068e-15 : ℝ) := by constructor <;> norm_num

theorem london_moment : (1.13e-8 : ℝ) < 2 * 9.10938e-31 * 1000 / 1.602177e-19 ∧
    2 * 9.10938e-31 * 1000 / 1.602177e-19 < (1.14e-8 : ℝ) := by constructor <;> norm_num

end

end WikiPhysics.LondonEquations
