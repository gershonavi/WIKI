import WikiPhysics.Basic

/-!
# Carrier generation and recombination (יצירה ורקומבינציה של נושאי מטען)

**No experimental axiom**: the silicon parameters (`n_i`, `B`, `α`) are used as
inputs for worked examples; nothing here predicts a measured value.

Checks:
* `mass_action`: `N_c e^{−a} · N_v e^{−b} = N_c N_v e^{−(a+b)}` (Fermi level cancels when
  `a + b = E_g/kT`);
* `net_rate_zero`: `B(n p − n_i²) = 0` in equilibrium (`n p = n_i²`), positive under
  injection, negative under depletion;
* `beer_lambert`: `G = −dΦ/dx = αΦ₀e^{−αx}` (derivative computed);
* `multiplication`: the geometric series of avalanche generations,
  `Σ (αW)ᵏ (1 − αW) = 1 − (αW)^N`, and `1/(1 − 0.5) = 2`, `1/(1 − 0.9) = 10`;
* worked numbers: `p₀ = (9.65e9)²/1e16` between 9312 and 9313; generation current
  `1.602e-19 · (9.65e9/2e-6) · 1e-4` between 7.72e-8 and 7.74e-8 A/cm²;
  `662000/3.6` between 183888 and 183889 pairs.
-/

namespace WikiPhysics.CarrierGeneration

open WikiPhysics

theorem mass_action (Nc Nv a b : ℝ) :
    Nc * Real.exp (-a) * (Nv * Real.exp (-b)) = Nc * Nv * Real.exp (-(a + b)) := by
  rw [neg_add, Real.exp_add]; ring

theorem net_rate_zero (B n p ni : ℝ) (h : n * p = ni ^ 2) : B * (n * p - ni ^ 2) = 0 := by
  rw [h]; ring

theorem net_rate_sign (B n p ni : ℝ) (hB : 0 < B) :
    (ni ^ 2 < n * p → 0 < B * (n * p - ni ^ 2)) ∧ (n * p < ni ^ 2 → B * (n * p - ni ^ 2) < 0) := by
  constructor
  · intro h; exact mul_pos hB (by linarith)
  · intro h; exact mul_neg_of_pos_of_neg hB (by linarith)

theorem beer_lambert (Φ0 α x : ℝ) :
    HasDerivAt (fun x => Φ0 * Real.exp (-(α * x))) (-(α * Φ0 * Real.exp (-(α * x)))) x := by
  have hl : HasDerivAt (fun x => -(α * x)) (-α) x := by
    simpa using ((hasDerivAt_id x).const_mul α).neg
  have := (hl.exp).const_mul Φ0
  convert this using 1; ring

theorem avalanche_series (q : ℝ) (N : ℕ) :
    (Finset.range N).sum (fun k => q ^ k) * (1 - q) = 1 - q ^ N := by
  induction N with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, add_mul, ih]; ring

theorem multiplication_examples : (1:ℝ) / (1 - 0.5) = 2 ∧ (1:ℝ) / (1 - 0.9) = 10 ∧
    (1:ℝ) / (1 - 0.99) = 100 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

theorem worked_numbers :
    (9312:ℝ) < (9.65e9) ^ 2 / 1e16 ∧ (9.65e9:ℝ) ^ 2 / 1e16 < 9313 ∧
    (7.72e-8:ℝ) < 1.602e-19 * (9.65e9 / 2e-6) * 1e-4 ∧
    (1.602e-19:ℝ) * (9.65e9 / 2e-6) * 1e-4 < 7.74e-8 ∧
    (183888:ℝ) < 662000 / 3.6 ∧ (662000:ℝ) / 3.6 < 183889 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

end WikiPhysics.CarrierGeneration
