import Mathlib

/-!
# Space charge — מטען מרחבי

* `relaxation`: ρ₀ e^(−kt) solves ρ' = −kρ with k = σ/ε.
* `mott_gurney_field`: E² = 2Jx/(εμ) has derivative 2J/(εμ), so εμ/2·(E²)' = J.
* `mott_gurney`: V² = (4/9)(2J/(εμ))L³ gives J = (9/8) εμ V²/L³.
* `depletion_width`: V = eNW²/(2ε) gives W² = 2εV/(eN).
* `beam_cancellation`: E − v(vE/c²) = E(1 − v²/c²).
* `child_constant`, `child_example`, `oled`, `depletion_silicon`, `beam`, `cable`, `cloud`: the worked numbers.

No experimental axiom: the data are typical values, not one particular measurement.
-/

namespace WikiPhysics.SpaceChargeBasics

noncomputable section

theorem relaxation (r k t : ℝ) : HasDerivAt (fun s => r * Real.exp (-k * s)) (-k * (r * Real.exp (-k * t))) t := by
  have h1 : HasDerivAt (fun s : ℝ => -k * s) (-k) t := by simpa using (hasDerivAt_id t).const_mul (-k)
  have h2 := ((Real.hasDerivAt_exp (-k * t)).comp t h1).const_mul r
  convert h2 using 1
  ring

theorem mott_gurney_field (J c x : ℝ) (hc : c ≠ 0) :
    HasDerivAt (fun s => 2 * J / c * s) (2 * J / c) x ∧ c / 2 * (2 * J / c) = J := by
  constructor
  · simpa using (hasDerivAt_id x).const_mul (2 * J / c)
  · first | (field_simp; done) | (field_simp; ring)

theorem mott_gurney (V J c L : ℝ) (hc : c ≠ 0) (hL : L ≠ 0) (h : V ^ 2 = 4 / 9 * (2 * J / c) * L ^ 3) :
    J = 9 / 8 * c * V ^ 2 / L ^ 3 := by
  rw [h]
  first | (field_simp; done) | (field_simp; ring) | (field_simp; norm_num)

theorem depletion_width (V e N W ε : ℝ) (he : e ≠ 0) (hN : N ≠ 0) (hε : ε ≠ 0) (h : V = 1 / 2 * (e * N * W / ε) * W) :
    W ^ 2 = 2 * ε * V / (e * N) := by
  rw [h]
  first | (field_simp; done) | (field_simp; ring)

theorem beam_cancellation (E v c : ℝ) : E - v * (v * E / c ^ 2) = E * (1 - v ^ 2 / c ^ 2) := by ring

theorem child_constant : (2.33e-6 : ℝ) ^ 2 < (4 * 8.854188e-12 / 9) ^ 2 * (2 * 1.602177e-19 / 9.10938e-31) ∧
    ((4 : ℝ) * 8.854188e-12 / 9) ^ 2 * (2 * 1.602177e-19 / 9.10938e-31) < 2.34e-6 ^ 2 := by constructor <;> norm_num

theorem child_example : (100 : ℝ) ^ 3 = 1000 ^ 2 ∧ (582 : ℝ) < 2.333e-6 * 1000 / 0.002 ^ 2 ∧ (2.333e-6 : ℝ) * 1000 / 0.002 ^ 2 < 584 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

theorem oled : (746 : ℝ) < 9 / 8 * (3 * 8.854e-12) * 1e-9 * 5 ^ 2 / 100e-9 ^ 3 ∧
    (9 : ℝ) / 8 * (3 * 8.854e-12) * 1e-9 * 5 ^ 2 / 100e-9 ^ 3 < 748 := by constructor <;> norm_num

theorem depletion_silicon : (0.300e-6 : ℝ) ^ 2 < 2 * (11.7 * 8.854e-12) * 0.7 / (1.602e-19 * 1e22) ∧
    (2 : ℝ) * (11.7 * 8.854e-12) * 0.7 / (1.602e-19 * 1e22) < 0.302e-6 ^ 2 := by constructor <;> norm_num

theorem beam : (3070 : ℝ) < 0.01 / (2 * Real.pi * 8.854e-12 * 1e-3 * 5.85e7) ∧
    0.01 / (2 * Real.pi * 8.854e-12 * 1e-3 * 5.85e7) < (3075 : ℝ) := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  constructor
  · rw [lt_div_iff₀ (by positivity)]; norm_num; linarith
  · rw [div_lt_iff₀ (by positivity)]; norm_num; linarith

theorem beam_spread : (0.78e-3 : ℝ) < 1 / 2 * (1.602177e-19 * 3072 / 9.10938e-31) * (0.1 / 5.85e7) ^ 2 ∧
    (1 : ℝ) / 2 * (1.602177e-19 * 3072 / 9.10938e-31) * (0.1 / 5.85e7) ^ 2 < 0.80e-3 := by constructor <;> norm_num

theorem cable : (9.8e6 : ℝ) < 1 * 2e-4 / (2.3 * 8.854e-12) ∧ (1 : ℝ) * 2e-4 / (2.3 * 8.854e-12) < 9.9e6 := by
  constructor <;> norm_num

theorem cloud : (3.5e5 : ℝ) < 8.988e9 * 40 / 1000 ^ 2 ∧ (8.988e9 : ℝ) * 40 / 1000 ^ 2 < 3.6e5 := by constructor <;> norm_num

end

end WikiPhysics.SpaceChargeBasics
