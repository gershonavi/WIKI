import WikiPhysics.Basic

/-!
# Equilibrium thermodynamics

Checks for the Hebrew article "תרמודינמיקה של שיווי משקל":

* the extremum principles: for a system in contact with a reservoir at temperature `T`, the
  second law `dS + dS_res ≥ 0` with `dS_res = -dU/T` (fixed volume) gives `dU - T dS ≤ 0`, i.e.
  `dF ≤ 0`; with the reservoir also at pressure `p`, `dS_res = -(dU + p dV)/T` gives `dG ≤ 0`;
* a free piston between two ideal gases at the same `T`: `F(V₁)` is stationary where
  `n₁/V₁ = n₂/(V - V₁)`, i.e. `V₁ = n₁ V/(n₁ + n₂)` (equal pressures);
* N₂O₄ ⇌ 2 NO₂ at 298.15 K and 1 bar: `ΔG° = 2 × 51.31 - 97.89 = 4.73 kJ/mol`,
  `K = exp(-ΔG°/RT)` lies between 0.135 and 0.194, and starting from pure N₂O₄ the equilibrium
  extent satisfies `4ξ²/(1 - ξ²) = K`, i.e. `ξ² = K/(4 + K)`;
* canonical energy fluctuation of an ideal monatomic gas: `ΔE/⟨E⟩ = √(2/(3N))`, ≈ 8 % for N = 100;
* Carnot efficiency as the limit of an engine operating between two equilibrium states.
-/

namespace WikiPhysics.EquilibriumThermo

open WikiPhysics

/-! ## Extremum principles -/

/-- Constant `T`, `V`: from `dS - dU/T ≥ 0` (total entropy) follows `dU - T dS ≤ 0`. -/
theorem helmholtz_decreases (dS dU T : ℝ) (hT : 0 < T) (h : 0 ≤ dS - dU / T) :
    dU - T * dS ≤ 0 := by
  have : dU / T ≤ dS := by linarith
  rw [div_le_iff₀ hT] at this
  linarith

/-- Constant `T`, `p`: from `dS - (dU + p dV)/T ≥ 0` follows `dU + p dV - T dS ≤ 0`. -/
theorem gibbs_decreases (dS dU dV p T : ℝ) (hT : 0 < T) (h : 0 ≤ dS - (dU + p * dV) / T) :
    dU + p * dV - T * dS ≤ 0 := by
  have : (dU + p * dV) / T ≤ dS := by linarith
  rw [div_le_iff₀ hT] at this
  linarith

/-! ## Free piston -/

/-- `dF/dV₁ = -n₁RT/V₁ + n₂RT/(V-V₁) = 0` gives `V₁ = n₁V/(n₁+n₂)`. -/
theorem piston (n1 n2 V V1 : ℝ) (h1 : V1 ≠ 0) (h2 : V - V1 ≠ 0) (hn : n1 + n2 ≠ 0)
    (h : n1 / V1 = n2 / (V - V1)) : V1 = n1 * V / (n1 + n2) := by
  rw [div_eq_div_iff h1 h2] at h
  rw [eq_div_iff hn]
  linarith

theorem piston_example : (1 : ℝ) * 100 / (1 + 3) = 25 := by norm_num

/-! ## N₂O₄ ⇌ 2 NO₂ -/

theorem dG0 : (2 : ℝ) * 51.31 - 97.89 = 4.73 := by norm_num

/-- `ΔG°/RT` at 298.15 K: between 1.90 and 1.91 (dimensionless). -/
theorem dG0_over_RT : 1.90 < 4730 / (R * 298.15) ∧ 4730 / (R * 298.15) < 1.91 := by
  have hR : R = 8.31446261815324 := by norm_num [R, kB, NA]
  rw [hR]; constructor <;> norm_num

/-- `K = exp(-ΔG°/RT)`: since `1.90 < ΔG°/RT < 2`, `e^{-2} < K < e^{-1.9}`; with
`e < 2.7183` and `e^{1.9} ≥ e·(1 + 0.9)`, `0.135 < K < 0.194`. -/
theorem K_bounds (x : ℝ) (h1 : 1.90 < x) (h2 : x < 2) :
    0.135 < Real.exp (-x) ∧ Real.exp (-x) < 0.194 := by
  have e1 := Real.exp_one_lt_d9
  have e2 := Real.exp_one_gt_d9
  constructor
  · have : Real.exp (-2) < Real.exp (-x) := Real.exp_lt_exp.mpr (by linarith)
    have h2e : Real.exp (-2) = 1 / Real.exp 1 ^ 2 := by
      rw [← Real.exp_nat_mul, one_div, ← Real.exp_neg]; norm_num
    have : (0.135 : ℝ) < 1 / Real.exp 1 ^ 2 := by
      rw [lt_div_iff₀ (by positivity)]; nlinarith [Real.exp_pos 1]
    linarith
  · have hlt : Real.exp (-x) < Real.exp (-1.9) := Real.exp_lt_exp.mpr (by linarith)
    have hb : 0.9 + 1 ≤ Real.exp 0.9 := Real.add_one_le_exp 0.9
    have hsplit : Real.exp 1.9 = Real.exp 1 * Real.exp 0.9 := by
      rw [← Real.exp_add]; norm_num
    have hpos : 0 < Real.exp 1.9 := Real.exp_pos _
    have hge : 5.16 < Real.exp 1.9 := by rw [hsplit]; nlinarith [Real.exp_pos 1, Real.exp_pos 0.9]
    have hneg : Real.exp (-1.9) = 1 / Real.exp 1.9 := by rw [Real.exp_neg, one_div]
    have : 1 / Real.exp 1.9 < 0.194 := by
      rw [div_lt_iff₀ hpos]; nlinarith
    linarith

/-- Equilibrium extent from pure N₂O₄: `4ξ²/(1-ξ²) = K` iff `ξ² = K/(4+K)`. -/
theorem extent (ξ K : ℝ) (h1 : ξ ^ 2 ≠ 1) (h4 : 4 + K ≠ 0) :
    4 * ξ ^ 2 / (1 - ξ ^ 2) = K ↔ ξ ^ 2 = K / (4 + K) := by
  have h1' : 1 - ξ ^ 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  rw [div_eq_iff h1', eq_div_iff h4]
  constructor <;> intro h <;> linarith

/-- With `K` between 0.135 and 0.194, `ξ² = K/(4+K)` lies between 0.0326 and 0.0463. -/
theorem extent_bounds (K : ℝ) (h1 : 0.135 < K) (h2 : K < 0.194) :
    0.0326 < K / (4 + K) ∧ K / (4 + K) < 0.0463 := by
  have hp : 0 < 4 + K := by linarith
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

/-! ## Fluctuations -/

/-- `⟨E⟩ = (3/2)N kT`, `Var E = kT² C_V = (3/2)N (kT)²`: `Var E/⟨E⟩² = 2/(3N)`. -/
theorem fluct (N kT : ℝ) (hN : N ≠ 0) (hk : kT ≠ 0) :
    (3 / 2 * N * kT ^ 2) / (3 / 2 * N * kT) ^ 2 = 2 / (3 * N) := by
  field_simp <;> ring

theorem fluct_100 : 0.081 < Real.sqrt (2 / (3 * 100)) ∧ Real.sqrt (2 / (3 * 100)) < 0.082 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-! ## Carnot -/

theorem carnot (Th Tc : ℝ) (h : 0 < Tc) (hh : Tc < Th) : 0 < 1 - Tc / Th ∧ 1 - Tc / Th < 1 := by
  have hTh : 0 < Th := by linarith
  constructor
  · rw [sub_pos, div_lt_one hTh]; exact hh
  · have : 0 < Tc / Th := div_pos h hTh
    linarith

end WikiPhysics.EquilibriumThermo
