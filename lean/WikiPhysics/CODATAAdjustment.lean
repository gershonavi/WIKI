import WikiPhysics.Basic

/-!
# CODATA: least-squares adjustment

* `rydberg_within_error_bar`: α² m_e c/(2h) with the 2022 values reproduces R∞ = 10973731.568157(12) m⁻¹ to better than 0.01 m⁻¹.
  The bar of R∞ is **published**; the tolerance 0.01 also covers the published uncertainties of α and m_e. It is a consistency check:
  the recommended m_e is itself derived from R∞;
* `weighted_mean_minimises`: the weighted mean minimises χ² for two measurements; `mean_example`;
* `linked_example`, `linked_unique`: the three-equation example and its normal equations;
* `G_mean_within_error_bar`: the mean of the two 2018 torsion-balance results lies inside the recommended 6.67430(15)
  (**published** bar); `birge`: their χ² is between 7.3 and 7.5;
* `planck_1998`, `planck_2014`: recommended values that lie more than 2σ away from, and within 2σ of, the later exact value.

**Not checked:** the real adjustment with its hundred-odd inputs, correlations, or the choice of the expansion factor 3.9.
-/

namespace WikiPhysics.CODATAAdjustment

noncomputable section

def Rcalc : ℝ := (7.2973525643e-3) ^ 2 * 9.1093837139e-31 * 299792458 / (2 * 6.62607015e-34)

axiom Rinf : ℝ
axiom Rinf_bar : 10973731.568145 ≤ Rinf ∧ Rinf ≤ 10973731.568169

theorem Rcalc_bounds : 10973731.560 < Rcalc ∧ Rcalc < 10973731.576 := by
  unfold Rcalc; constructor <;> norm_num

theorem rydberg_within_error_bar : |Rcalc - Rinf| < 0.01 := by
  have h := Rcalc_bounds
  have m := Rinf_bar
  rw [abs_lt]; constructor <;> linarith [h.1, h.2, m.1, m.2]

theorem weighted_mean_minimises (w1 w2 x1 x2 x : ℝ) (h1 : 0 < w1) (h2 : 0 < w2) :
    w1 * ((w1 * x1 + w2 * x2) / (w1 + w2) - x1) ^ 2 + w2 * ((w1 * x1 + w2 * x2) / (w1 + w2) - x2) ^ 2
      ≤ w1 * (x - x1) ^ 2 + w2 * (x - x2) ^ 2 := by
  set m := (w1 * x1 + w2 * x2) / (w1 + w2) with hm
  have hs : 0 < w1 + w2 := by linarith
  have e : m * (w1 + w2) = w1 * x1 + w2 * x2 := by rw [hm]; exact div_mul_cancel₀ _ hs.ne'
  have k : w1 * (x - x1) ^ 2 + w2 * (x - x2) ^ 2 - (w1 * (m - x1) ^ 2 + w2 * (m - x2) ^ 2) = (w1 + w2) * (x - m) ^ 2 := by
    linear_combination (2 * x - 2 * m) * e
  have : 0 ≤ (w1 + w2) * (x - m) ^ 2 := by positivity
  linarith

theorem mean_example : (1 / 0.1 ^ 2 * 10 + 1 / 0.2 ^ 2 * 10.3 : ℚ) / (1 / 0.1 ^ 2 + 1 / 0.2 ^ 2) = 10.06 := by norm_num

theorem linked_example : (2 * 2.1 + 3.1 : ℚ) = 7.3 ∧ (2.1 + 2 * 3.1 : ℚ) = 8.3 := by constructor <;> norm_num

theorem linked_unique (a b : ℝ) (h1 : 2 * a + b = 7.3) (h2 : a + 2 * b = 8.3) : a = 2.1 ∧ b = 3.1 := by
  constructor <;> linarith

axiom G_rec : ℝ
axiom G_bar : 6.67415 ≤ G_rec ∧ G_rec ≤ 6.67445

theorem G_mean_within_error_bar : (6.67415 : ℝ) ≤ (6.674184 + 6.674484) / 2 ∧ ((6.674184 + 6.674484) / 2 : ℝ) ≤ 6.67445 ∧
    |((6.674184 + 6.674484) / 2 : ℝ) - G_rec| < 0.0002 := by
  have m := G_bar
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [abs_lt]; constructor <;> linarith [m.1, m.2]

theorem birge : (7.3 : ℝ) < 2 * (0.000150 / 0.000078) ^ 2 ∧ (2 * (0.000150 / 0.000078) ^ 2 : ℝ) < 7.5 := by constructor <;> norm_num

theorem planck_1998 : (2 * 0.00000052 : ℝ) < 6.62607015 - 6.62606876 := by norm_num

theorem planck_2014 : (6.62607015 - 6.626070040 : ℝ) < 2 * 0.000000081 := by norm_num

end

end WikiPhysics.CODATAAdjustment
