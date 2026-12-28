import WikiPhysics.Basic

/-!
# Extremal black hole (חור שחור קיצוני)

Units `G = c = 1`.

Exact statements:
* `horizons`: `r² - 2Mr + Q² = (r - r₊)(r - r₋)` with `r± = M ± √(M²-Q²)`; `merge`: they coincide for `Q = M`;
* `no_horizon`: for `|Q| > M ≥ 0` the function `r² - 2Mr + Q²` has no zero;
* `surface_gravity`: the derivative of `f = (r-p)(r-m)/r²` at `r = p` is `(p-m)/p²`, zero when the horizons merge;
* `infinite_throat`: `r + M ln(r-M)` is an antiderivative of `r/(r-M) = 1/√f`;
* `binding`: released fractions 5.7 % and 42 %; `slow_approach`: the worked infall example.

Experiment (one axiom):
* `spin` with `spin_bar`: spin of Cygnus X-1, `a* > 0.983` (3σ lower limit, Gou et al., ApJ 790, 29, 2014; from
  continuum fitting, model-dependent), together with the Kerr bound `a* ≤ 1`.
* `horizon_of_cygnus`: its horizon radius is below 1.19 M; `schwarzschild_outside_error_bar`: spin 0 is excluded.

Not proved: the Kerr orbits themselves, the Thorne limit, state counting, the Kehle–Unger construction.
-/

namespace WikiPhysics.ExtremalBlackHole

noncomputable section

open Real

theorem horizons (M Q r : ℝ) (h : Q ^ 2 ≤ M ^ 2) :
    r ^ 2 - 2 * M * r + Q ^ 2 = (r - (M + √(M ^ 2 - Q ^ 2))) * (r - (M - √(M ^ 2 - Q ^ 2))) := by
  have hs : √(M ^ 2 - Q ^ 2) ^ 2 = M ^ 2 - Q ^ 2 := Real.sq_sqrt (by linarith)
  linear_combination hs

theorem merge (M : ℝ) : M + √(M ^ 2 - M ^ 2) = M - √(M ^ 2 - M ^ 2) := by simp

theorem no_horizon (M Q r : ℝ) (h : M ^ 2 < Q ^ 2) : 0 < r ^ 2 - 2 * M * r + Q ^ 2 := by
  nlinarith [sq_nonneg (r - M)]

theorem example_5_4 : (8 - 5 : ℝ) ^ 2 = 5 ^ 2 - 4 ^ 2 ∧ (2 - 5 : ℝ) ^ 2 = 5 ^ 2 - 4 ^ 2 := by norm_num

theorem surface_gravity (p m : ℝ) (hp : p ≠ 0) :
    HasDerivAt (fun r : ℝ => (r - p) * (r - m) / r ^ 2) ((p - m) / p ^ 2) p := by
  have h1 : HasDerivAt (fun r : ℝ => r - p) 1 p := (hasDerivAt_id p).sub_const p
  have h2 : HasDerivAt (fun r : ℝ => r - m) 1 p := (hasDerivAt_id p).sub_const m
  have h3 : HasDerivAt (fun r : ℝ => r ^ 2) (2 * p) p := by simpa using hasDerivAt_pow 2 p
  have h := (h1.mul h2).div h3 (pow_ne_zero 2 hp)
  convert h using 1
  simp only [Pi.mul_apply, sub_self]
  field_simp
  try ring

theorem zero_temperature (p : ℝ) : (p - p) / p ^ 2 = 0 := by simp

theorem infinite_throat (M r : ℝ) (h : M < r) : HasDerivAt (fun r => r + M * log (r - M)) (r / (r - M)) r := by
  have hne : r - M ≠ 0 := (sub_pos.mpr h).ne'
  have h1 : HasDerivAt (fun r : ℝ => r - M) 1 r := (hasDerivAt_id r).sub_const M
  have h2 := (hasDerivAt_id r).add ((h1.log hne).const_mul M)
  convert h2 using 1
  field_simp
  ring

/-- released fractions of the rest mass -/
theorem binding : (0.942 : ℝ) < √(8 / 9) ∧ √(8 / 9) < (0.943 : ℝ) ∧ (0.577 : ℝ) < √(1 / 3) ∧ √(1 / 3) < (0.578 : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- `M = 10`, `Q = 9`, outer horizon between 14.3 and 14.4; allowed charge of a unit-mass particle -/
theorem slow_approach : (4.35 : ℝ) < √(10 ^ 2 - 9 ^ 2) ∧ √(10 ^ 2 - 9 ^ 2) < (4.36 : ℝ) ∧
    (1.59 : ℝ) < 14.35 / 9 ∧ (14.36 / 9 : ℝ) < (1.6 : ℝ) ∧ ((10 + 1) - (9 + 1.6) : ℝ) = 0.4 := by
  refine ⟨?_, ?_, by norm_num, by norm_num, by norm_num⟩
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-! ## Cygnus X-1 -/

axiom spin : ℝ
axiom spin_bar : (0.983 : ℝ) < spin ∧ spin ≤ 1

theorem schwarzschild_outside_error_bar : spin ≠ 0 := by
  have := spin_bar.1
  intro h
  rw [h] at this
  norm_num at this

theorem horizon_of_cygnus : 1 + √(1 - spin ^ 2) < (1.19 : ℝ) := by
  obtain ⟨h1, _⟩ := spin_bar
  have h2 : (0.983 : ℝ) ^ 2 < spin ^ 2 := by gcongr
  have h3 : √(1 - spin ^ 2) < (0.19 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    have : (1 : ℝ) - 0.983 ^ 2 < 0.19 ^ 2 := by norm_num
    linarith
  linarith

end

end WikiPhysics.ExtremalBlackHole
