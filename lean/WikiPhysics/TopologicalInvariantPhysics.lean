import WikiPhysics.Basic

/-!
# Topological invariants in physics (אינווריאנט טופולוגי)

* `winding_integer`: for a closed sequence of angles the sum of the steps, each corrected by a multiple of 2π, is 2π times an integer;
* `example_one`, `example_zero`: the two walks of the article, in degrees;
* `gap`: `|v + w e^{ik}|² ≥ (v − w)²`; `edge`: `aₙ = (−v/w)ⁿ` satisfies `v aₙ + w aₙ₊₁ = 0`; `edge_decays`;
  `first_cell`: 75 % of the weight for v/w = 1/2;
* `circulation`: h/m for helium-4.

Data (axioms, published errors): `flux`, the first step of the flux trapped in a tin cylinder in units of h/2e, 1 ± 0.2
(Deaver, Fairbank 1961); `hallDiff`, relative difference of the quantised resistance of graphene and GaAs, 0 ± 8.7·10⁻¹¹
(Janssen et al., Metrologia 49, 294, 2012). `pairs_within_error_bar`, `single_charge_outside_error_bar`, `universality_within_error_bar`.

Not checked: invariance under continuous deformation, the bulk-boundary correspondence in general, liquid crystals, DNA.
-/

namespace WikiPhysics.TopologicalInvariantPhysics

noncomputable section

open Real

theorem winding_integer (N : ℕ) (θ : ℕ → ℝ) (n : ℕ → ℤ) (closed : θ N = θ 0) :
    ∑ i ∈ Finset.range N, (θ (i + 1) - θ i + 2 * π * (n i : ℝ))
      = 2 * π * ((∑ i ∈ Finset.range N, n i : ℤ) : ℝ) := by
  rw [Finset.sum_add_distrib, Finset.sum_range_sub, closed, sub_self, zero_add, ← Finset.mul_sum]
  push_cast
  ring

theorem example_one : (150 - 30) + (270 - 150) + (30 - 270 + 360) = (360 : ℤ) := by norm_num
theorem example_zero : (80 - 30) + (350 - 80 - 360) + (30 - 350 + 360) = (0 : ℤ) := by norm_num

theorem gap (v w k : ℝ) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    (v - w) ^ 2 ≤ (v + w * cos k) ^ 2 + (w * sin k) ^ 2 := by
  have s := sin_sq_add_cos_sq k
  have c := neg_one_le_cos k
  have m : 0 ≤ v * w * (1 + cos k) := mul_nonneg (mul_nonneg hv hw) (by linarith)
  have e : (v + w * cos k) ^ 2 + (w * sin k) ^ 2 = v ^ 2 + 2 * v * w * cos k + w ^ 2 * (sin k ^ 2 + cos k ^ 2) := by ring
  rw [e, s]
  linarith [m, (by ring : v * w * (1 + cos k) = v * w + v * w * cos k)]

theorem edge (v w : ℝ) (hw : w ≠ 0) (n : ℕ) : v * (-v / w) ^ n + w * (-v / w) ^ (n + 1) = 0 := by
  have h : w * (-v / w) = -v := by rw [mul_div_assoc', mul_div_cancel_left₀ _ hw]
  rw [pow_succ]
  calc v * (-v / w) ^ n + w * ((-v / w) ^ n * (-v / w)) = (-v / w) ^ n * (v + w * (-v / w)) := by ring
    _ = 0 := by rw [h]; ring

theorem edge_decays (v w : ℝ) (hv : 0 < v) (h : v < w) : |(-v / w)| < 1 := by
  have hw : 0 < w := lt_trans hv h
  rw [abs_div, abs_neg, abs_of_pos hv, abs_of_pos hw, div_lt_one hw]
  exact h

theorem first_cell : (1 / (1 / (1 - 1 / 4)) : ℝ) = 0.75 := by norm_num

theorem circulation : (0.99e-7 : ℝ) < 6.62607015e-34 / 6.6465e-27 ∧ (6.62607015e-34 / 6.6465e-27 : ℝ) < 1.0e-7 := by
  constructor <;> norm_num

axiom flux : ℝ
axiom flux_bar : (pm 1 0.2).mem flux

theorem pairs_within_error_bar : (pm 1 0.2).mem 1 := by
  constructor
  · show (1 : ℝ) - 0.2 ≤ 1
    norm_num
  · show (1 : ℝ) ≤ 1 + 0.2
    norm_num

/-- carriers of charge e would give the step h/e, two units -/
theorem single_charge_outside_error_bar : flux < 2 := by
  have h : flux ≤ (1 : ℝ) + 0.2 := flux_bar.2
  norm_num at h
  linarith

axiom hallDiff : ℝ
axiom hallDiff_bar : (pm 0 8.7e-11).mem hallDiff

theorem universality_within_error_bar : (pm 0 8.7e-11).mem 0 := by
  constructor
  · show (0 : ℝ) - 8.7e-11 ≤ 0
    norm_num
  · show (0 : ℝ) ≤ 0 + 8.7e-11
    norm_num

end

end WikiPhysics.TopologicalInvariantPhysics
