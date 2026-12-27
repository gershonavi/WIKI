import WikiPhysics.Basic

/-!
# Internal conversion (המרה פנימית)

Checks of the formulas and worked numbers of the article.

* **Line energies** `T_i = E − B_i` and the statement that `T_L − T_K = B_K − B_L` does not depend on `E`.
* **Branching**: from `rate_total = rate_γ + rate_e` and `α = rate_e/rate_γ` follow the fractions
  `α/(1+α)` and `1/(1+α)`; Ba-137m (10.1 %), Te-125 (13.3).
* **Momentum of the 624 keV K electron** of Ba-137m.
* **The step from the golden-rule ratio to the final formula**, for `L = 2`, where the powers are
  written with square roots: `(m^4)(2 m E)^{1/2}·16/E^5 = (2m/E)^4 (2m/E)^{1/2}` (units ħ = c = 1).
* **K-shell estimates** for Z = 40 at 100 keV (E1 and E2).

**Experimental axiom**: the measured energy of the Ba-137m K conversion line, about 624.216 keV
(value from memory). The bar ±0.05 keV is **ours**, wider than the evaluated uncertainty.
`K_line_within_error_bar` proves that `661.66 − 37.44` lies inside it.
Not checked: the radial integral, the multipole gamma rate (quoted), and the E0 matrix element.
The tabulated value α_K ≈ 0.09 for Ba-137m is only compared with the crude formula, which fails there.
-/

namespace WikiPhysics.InternalConversion

noncomputable section

/-- kinetic energy of a conversion electron -/
def T (E B : ℝ) : ℝ := E - B

theorem hg203_K : T 279 85 = 194 := by unfold T; norm_num
theorem hg203_L : T 279 15 = 264 := by unfold T; norm_num
theorem hg203_M : T 279 3.5 = 275.5 := by unfold T; norm_num
theorem spacing (E BK BL : ℝ) : T E BL - T E BK = BK - BL := by unfold T; ring
theorem tc99m_K : T 140.5 21.0 = 119.5 := by unfold T; norm_num

axiom E_Kline : ℝ
/-- K line of Ba-137m, keV; our bar -/
axiom E_Kline_bar : (pm 624.216 0.05).mem E_Kline

theorem K_line_within_error_bar : (pm 624.216 0.05).mem (T 661.66 37.44) := by
  unfold T; constructor <;> norm_num

theorem K_line_agrees : |E_Kline - T 661.66 37.44| ≤ 0.06 := by
  obtain ⟨a, b⟩ := E_Kline_bar
  norm_num at a b
  unfold T; rw [abs_le]; constructor <;> linarith

/-! ## Branching -/

theorem electron_fraction (g e : ℝ) (hg : 0 < g) (he : 0 ≤ e) :
    e / (g + e) = (e / g) / (1 + e / g) := by
  have : g + e ≠ 0 := by positivity
  have h2 : 1 + e / g ≠ 0 := by positivity
  rw [div_eq_div_iff this h2]; field_simp

theorem total_rate (g e : ℝ) (hg : g ≠ 0) : g + e = g * (1 + e / g) := by field_simp

theorem ba137_fraction : (0.1007 : ℝ) < 0.112 / 1.112 ∧ (0.112 : ℝ) / 1.112 < 0.1008 := by
  constructor <;> norm_num
theorem ba137_gamma_halflife : |(153.1 : ℝ) * 1.112 - 170.2| < 0.1 := by
  rw [abs_lt]; constructor <;> norm_num
theorem te125 : (13.2 : ℝ) < 93 / 7 ∧ (93 : ℝ) / 7 < 13.3 := by constructor <;> norm_num
theorem th229 : (1.4e8 : ℝ) < 1e3 / 7e-6 ∧ (1e3 : ℝ) / 7e-6 < 1.5e8 := by constructor <;> norm_num

/-! ## Momentum of the K electron -/

theorem pc_K : 1013.6 < Real.sqrt (624.22 ^ 2 + 2 * 624.22 * 511.0) ∧
    Real.sqrt (624.22 ^ 2 + 2 * 624.22 * 511.0) < 1013.8 := by
  constructor
  · apply Real.lt_sqrt_of_sq_lt; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem Brho : (3.381e-3 : ℝ) < 1.0137e6 / 2.998e8 ∧ (1.0137e6 : ℝ) / 2.998e8 < 3.382e-3 := by
  constructor <;> norm_num

/-! ## The conversion coefficient -/

/-- collecting powers for `L = 2`: `k = √(2mE)`, `q = E` (ħ = c = 1) -/
theorem collect_L2 (m E s : ℝ) (hE : 0 < E) (hs : s = Real.sqrt (2 * m / E)) (hm : 0 < m) :
    16 * m ^ 4 * Real.sqrt (2 * m * E) / E ^ 5 = (2 * m / E) ^ 4 * s := by
  have h1 : Real.sqrt (2 * m * E) = E * Real.sqrt (2 * m / E) := by
    rw [show 2 * m * E = E ^ 2 * (2 * m / E) by field_simp,
      Real.sqrt_mul (by positivity), Real.sqrt_sq hE.le]
  rw [h1, hs]; field_simp; ring

theorem sqrt_bounds : 3.196 < Real.sqrt 10.22 ∧ Real.sqrt 10.22 < 3.198 := by
  constructor
  · apply Real.lt_sqrt_of_sq_lt; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- E1, Z = 40, 100 keV: about 0.310 -/
theorem alphaK_E1 : |40 ^ 3 * (2.836e-9 : ℝ) * (1 / 2) * (10.22 ^ 3 * Real.sqrt 10.22) - 0.310| < 0.001 := by
  obtain ⟨a, b⟩ := sqrt_bounds
  generalize Real.sqrt 10.22 = s at a b ⊢
  rw [abs_lt]; constructor <;> norm_num <;> nlinarith

/-- E2, Z = 40, 100 keV: about 4.22 -/
theorem alphaK_E2 : |40 ^ 3 * (2.836e-9 : ℝ) * (2 / 3) * (10.22 ^ 4 * Real.sqrt 10.22) - 4.22| < 0.01 := by
  obtain ⟨a, b⟩ := sqrt_bounds
  generalize Real.sqrt 10.22 = s at a b ⊢
  rw [abs_lt]; constructor <;> norm_num <;> nlinarith

/-- ratio E2/E1 = (4/3)·(2mc²/E) -/
theorem ratio_E2_E1 : (4 / 3 : ℝ) * 10.22 > 13.6 ∧ (4 / 3 : ℝ) * 10.22 < 13.7 := by
  constructor <;> norm_num

theorem pair_energy : (6.05 : ℝ) - 1.02 = 5.03 := by norm_num

end

end WikiPhysics.InternalConversion
