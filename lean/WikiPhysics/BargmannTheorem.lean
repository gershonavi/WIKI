import WikiPhysics.Basic

/-!
# Bargmann's theorem (משפט ברגמן)

**No experimental axiom**: a mathematical bound; the deuteron example uses the
measured binding energy only to fix the depth of a model square well (fit done
numerically, `z₀ = 1.878` taken as input).

Checks:
* `square_well_integral`: `∫₀^R r U₀ dr = U₀R²/2` in the antiderivative form
  `U₀R²/2 − U₀·0²/2`, and `(R√U₀)² /2 = U₀R²/2`;
* `no_state_z0_1_5`: `1.5 < π/2`, so a well with `z₀ = 1.5` has no s-wave state,
  and the Bargmann bound `1.5²/2 = 1.125` allows at most one;
* `z0_5`: `⌊5/π + 1/2⌋ = 2` (from `π` bounds: `2 ≤ 5/π + 1/2 < 3`), against the
  bound `12.5`;
* `delta_shell_threshold`: `κ(coth κR + 1)` → as the limit form, the condition
  for a bound state, `g R > 1`, matches Bargmann's `n₀ < gR`;
* `deuteron`: `1.878²/2 < 2`, so at most one s-wave bound state.
-/

namespace WikiPhysics.BargmannTheorem

open WikiPhysics

theorem square_well_integral (U0 R : ℝ) :
    U0 * R ^ 2 / 2 - U0 * 0 ^ 2 / 2 = U0 * R ^ 2 / 2 ∧
    (R * Real.sqrt U0) ^ 2 / 2 = U0 * R ^ 2 / 2 ∨ U0 < 0 := by
  by_cases h : 0 ≤ U0
  · left; refine ⟨by ring, ?_⟩
    rw [mul_pow, Real.sq_sqrt h]; ring
  · right; linarith

theorem no_state_z0_1_5 : (1.5:ℝ) < Real.pi / 2 ∧ (1.5:ℝ) ^ 2 / 2 = 1.125 := by
  have := Real.pi_gt_d2
  constructor
  · linarith
  · norm_num

theorem z0_5 : 2 ≤ 5 / Real.pi + 1 / 2 ∧ 5 / Real.pi + 1 / 2 < 3 ∧ (5:ℝ) ^ 2 / 2 = 12.5 := by
  have p1 := Real.pi_gt_d2
  have p2 := Real.pi_lt_d2
  have hp : 0 < Real.pi := Real.pi_pos
  refine ⟨?_, ?_, by norm_num⟩
  · have : 3 / 2 ≤ 5 / Real.pi := by rw [le_div_iff₀ hp]; linarith
    linarith
  · have : 5 / Real.pi < 5 / 2 := by rw [div_lt_iff₀ hp]; nlinarith
    linarith

/-- Delta shell, s wave: the bound-state condition `κ(coth κR + 1) = g` becomes
`g R > 1` at threshold (`κ → 0`, `κ coth κR → 1/R`); Bargmann gives `n₀ < g R`. -/
theorem delta_shell_threshold (g R : ℝ) (hR : 0 < R) (h : 1 / R < g) : 1 < g * R := by
  rw [div_lt_iff₀ hR] at h; linarith

theorem deuteron : (1.878:ℝ) ^ 2 / 2 < 2 := by norm_num

end WikiPhysics.BargmannTheorem
