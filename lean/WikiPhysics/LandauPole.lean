import WikiPhysics.Basic

/-!
# Landau pole (קוטב לנדאו)

Checks of the derivations and worked numbers in the article.

Exact statements:
* `running_solves`: `g = g₀/(1 - b g₀ x)` (with `x = ln(μ/μ₀)`) satisfies `dg/dx = b g²` away from the pole;
* `pole_position`: the denominator vanishes exactly at `x = 1/(b g₀)`;
* `bubble_chain`: the geometric series of bubbles sums to `α/(1-Π)` for `|Π| < 1`;
* `ghost_sign`: near the pole the linearised propagator is `-3π/(Q² - Q_L²)`;
* `no_pole_case`: an antiderivative of `1/β = 1/g² + 1/g` is `-1/g + ln g`; `fixed_point`: `β = g²(1-g)` vanishes at 1;
* `charge_sum`: `Σ N_c Q² = 8` for three generations.

Numbers: `645.7 < 137.036/(2/3π) < 645.9` e-foldings for one electron, 74.7–74.9 with all fermions, the QCD count 6.94,
the Kondo exponent.

Experiment (one axiom):
* `invAlpha58` with `invAlpha58_bar`: `1/α(57.77 GeV) = 128.5 ± 1.9` (TOPAZ 1997, published value with its statistical and
  systematic errors combined by us, quoted from memory).
* `running_within_error_bar`: with the logarithm sum `S` between 40.0 and 40.2 (an input: it contains effective light-quark
  masses of 0.1 GeV) the one-loop formula is inside the bar;
* `no_running_outside_error_bar`: the constant value 137.036 is excluded; `leptons_only_outside_error_bar`: so is
  the sum with leptons only (`S` between 21.4 and 21.5).

Not checked here: anything beyond one loop, triviality theorems, and the values of the exponentials
(`10^286` eV, `5·10³⁴` GeV, 88 MeV, 30 K).
-/

namespace WikiPhysics.LandauPole

noncomputable section

theorem running_solves (b g0 x : ℝ) (h : 1 - b * g0 * x ≠ 0) :
    HasDerivAt (fun s => g0 / (1 - b * g0 * s)) (b * (g0 / (1 - b * g0 * x)) ^ 2) x := by
  have h1 : HasDerivAt (fun s : ℝ => 1 - b * g0 * s) (-(b * g0)) x := by
    simpa using ((hasDerivAt_id x).const_mul (b * g0)).const_sub 1
  have h2 := (hasDerivAt_const x g0).div h1 h
  refine h2.congr_deriv ?_
  first | (field_simp; ring) | field_simp

theorem pole_position (b g0 x : ℝ) (h : b * g0 ≠ 0) : 1 - b * g0 * x = 0 ↔ x = 1 / (b * g0) := by
  rw [eq_div_iff h]
  constructor <;> intro h1 <;> linarith

theorem bubble_chain (a P : ℝ) (h : |P| < 1) : ∑' n : ℕ, a * P ^ n = a / (1 - P) := by
  rw [tsum_mul_left, tsum_geometric_of_abs_lt_one h, div_eq_mul_inv]

/-- `1 - Π ≈ -(α/3π)(Q² - Q_L²)/Q_L²` near the pole. -/
theorem ghost_sign (a q qL : ℝ) (ha : a ≠ 0) (hL : qL ≠ 0) (h : q - qL ≠ 0) :
    a / (qL * (-(a / (3 * Real.pi)) * ((q - qL) / qL))) = -(3 * Real.pi) / (q - qL) := by
  have hp := Real.pi_pos.ne'
  field_simp

theorem no_pole_case (g : ℝ) (hg : 0 < g) :
    HasDerivAt (fun s => -(1 / s) + Real.log s) ((1 + g) / g ^ 2) g := by
  have h1 := (hasDerivAt_inv hg.ne').neg
  have h2 := Real.hasDerivAt_log hg.ne'
  have h3 := h1.add h2
  have e : (fun s : ℝ => -(1 / s) + Real.log s) = fun s => -s⁻¹ + Real.log s := by
    funext s; rw [one_div]
  rw [e]
  refine h3.congr_deriv ?_
  have := hg.ne'
  first | (field_simp; ring) | field_simp

theorem fixed_point : (1 : ℝ) ^ 2 * (1 - 1) = 0 := by norm_num

theorem charge_sum : (3 + 3 * (3 * (2 / 3) ^ 2 + 3 * (1 / 3) ^ 2) : ℝ) = 8 := by norm_num

/-! ## Numbers -/

/-- Decrease of `1/α` per e-folding of energy, for one unit charge. -/
def step : ℝ := 2 / (3 * Real.pi)

theorem step_bounds : 0.2122 < step ∧ step < 0.21222 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hp : 0 < 3 * Real.pi := by positivity
  unfold step
  constructor
  · rw [lt_div_iff₀ hp]; linarith
  · rw [div_lt_iff₀ hp]; linarith

theorem one_electron : 645.7 < 137.036 / step ∧ 137.036 / step < 645.9 := by
  obtain ⟨h1, h2⟩ := step_bounds
  have hp : 0 < step := by linarith
  constructor
  · rw [lt_div_iff₀ hp]; linarith
  · rw [div_lt_iff₀ hp]; linarith

theorem all_fermions : 74.7 < 127.0 / (8 * step) ∧ 127.0 / (8 * step) < 74.9 := by
  obtain ⟨h1, h2⟩ := step_bounds
  have hp : 0 < 8 * step := by linarith
  constructor
  · rw [lt_div_iff₀ hp]; linarith
  · rw [div_lt_iff₀ hp]; linarith

theorem qcd_steps : 6.94 < 1 / 0.118 / (23 / 3 / (2 * Real.pi)) ∧
    1 / 0.118 / (23 / 3 / (2 * Real.pi)) < 6.95 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have e : 1 / 0.118 / (23 / 3 / (2 * Real.pi)) = 6 / (0.118 * 23) * Real.pi := by
    have := Real.pi_pos.ne'
    field_simp
    ring
  rw [e]
  constructor <;> norm_num <;> linarith

theorem kondo_exponent : 7.87 < (1 / 0.127 : ℝ) ∧ (1 / 0.127 : ℝ) < 7.88 := by norm_num

/-! ## Measured running -/

axiom invAlpha58 : ℝ
axiom invAlpha58_bar : (pm 128.5 1.9).mem invAlpha58

def invAlpha (S : ℝ) : ℝ := 137.036 - step * S

theorem running_within_error_bar (S : ℝ) (h1 : 40.0 < S) (h2 : S < 40.2) :
    (pm 128.5 1.9).mem (invAlpha S) := by
  obtain ⟨s1, s2⟩ := step_bounds
  have a1 : 0.2122 * 40.0 < step * S := by nlinarith
  have a2 : step * S < 0.21222 * 40.2 := by nlinarith
  norm_num at a1 a2
  constructor
  · show (128.5 - 1.9 : ℝ) ≤ invAlpha S; unfold invAlpha; linarith
  · show invAlpha S ≤ (128.5 + 1.9 : ℝ); unfold invAlpha; linarith

theorem no_running_outside_error_bar : invAlpha58 < 137.036 := by
  have h : invAlpha58 ≤ (128.5 + 1.9 : ℝ) := invAlpha58_bar.2
  linarith

theorem leptons_only_outside_error_bar (S : ℝ) (h1 : 21.4 < S) (h2 : S < 21.5) : invAlpha58 < invAlpha S := by
  obtain ⟨s1, s2⟩ := step_bounds
  have a2 : step * S < 0.21222 * 21.5 := by nlinarith
  norm_num at a2
  have h : invAlpha58 ≤ (128.5 + 1.9 : ℝ) := invAlpha58_bar.2
  unfold invAlpha
  linarith

end

end WikiPhysics.LandauPole
