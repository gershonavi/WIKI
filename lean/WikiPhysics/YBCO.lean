import WikiPhysics.Basic

/-!
# YBCO

* `density_within_error_bar`: the density from the unit cell and the atomic masses agrees with the reported 6.35 ± 0.10 g/cm³
  (**our** bar, chosen to cover the reported 6.3–6.4);
* `copper_valence`: neutrality gives 7/3, 2 and 5/3 for the mean copper charge at O₇, O₆.₅ and O₆;
* `dome`: numbers from the empirical parabola for T_c (the parabola itself is an input);
* `lower_field`: Φ₀/(4πλ²) lies between 7.3 and 7.32 mT; `upper_field`: Φ₀/(2πξ²) between 82 and 82.5 T;
* `xi_for_120T`: the coherence length that gives 120 T is 1.65–1.66 nm;
* `recipe`: masses for 10 g of product, and the mass balance.

**Not checked:** the depairing current, grain-boundary law, d-wave symmetry, and the 82 T versus 120 T comparison is stated in the
article as a spread of estimates, not as agreement.
-/

namespace WikiPhysics.YBCO

open Real

noncomputable section

def molar : ℝ := 88.906 + 2 * 137.327 + 3 * 63.546 + 7 * 15.999
def cell : ℝ := 3.82 * 3.89 * 11.68
def density : ℝ := molar * 1.66054 / cell

axiom density_meas : ℝ
axiom density_bar : 6.25 ≤ density_meas ∧ density_meas ≤ 6.45

theorem density_within_error_bar : 6.25 ≤ density ∧ density ≤ 6.45 ∧ |density - density_meas| < 0.15 := by
  have m := density_bar
  have h1 : 6.37 < density := by unfold density molar cell; norm_num
  have h2 : density < 6.38 := by unfold density molar cell; norm_num
  refine ⟨by linarith, by linarith, ?_⟩
  rw [abs_lt]; constructor <;> linarith [m.1, m.2]

theorem copper_valence (q x : ℝ) (h : 3 + 2 * 2 + 3 * q = 2 * x) :
    (x = 7 → q = 7 / 3) ∧ (x = 6.5 → q = 2) ∧ (x = 6 → q = 5 / 3) := by
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩ <;> rw [e] at h <;> linarith

theorem dome : (65 : ℝ) < 93 * (1 - 82.6 * (0.10 - 0.16) ^ 2) ∧ (93 * (1 - 82.6 * (0.10 - 0.16) ^ 2) : ℝ) < 65.4 ∧
    (0 : ℝ) < 1 - 82.6 * (0.05 - 0.16) ^ 2 ∧ (1 - 82.6 * (0.05 - 0.16) ^ 2 : ℝ) < 0.001 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem lower_field : 7.3e-3 < 2.068e-15 / (4 * π * (1.5e-7) ^ 2) ∧ 2.068e-15 / (4 * π * (1.5e-7) ^ 2) < 7.32e-3 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have p : (0 : ℝ) < 4 * π * (1.5e-7) ^ 2 := by positivity
  constructor
  · rw [lt_div_iff₀ p]; nlinarith
  · rw [div_lt_iff₀ p]; nlinarith

theorem upper_field : 82 < 2.068e-15 / (2 * π * (2e-9) ^ 2) ∧ 2.068e-15 / (2 * π * (2e-9) ^ 2) < 82.5 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have p : (0 : ℝ) < 2 * π * (2e-9) ^ 2 := by positivity
  constructor
  · rw [lt_div_iff₀ p]; nlinarith
  · rw [div_lt_iff₀ p]; nlinarith

/-- In units of 10⁻⁹ m: ξ² = Φ₀/(2πB) with Φ₀ = 2068 T nm². -/
theorem xi_for_120T (x : ℝ) (hx : 0 < x) (h : x ^ 2 * (2 * π * 120) = 2068) : 1.65 < x ∧ x < 1.66 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  constructor
  · by_contra hc
    push_neg at hc
    have : x ^ 2 ≤ 1.65 ^ 2 := by nlinarith
    nlinarith
  · by_contra hc
    push_neg at hc
    have : (1.66 : ℝ) ^ 2 ≤ x ^ 2 := by nlinarith
    nlinarith

theorem recipe :
    |(10 / 666.19 * (225.81 / 2) : ℝ) - 1.695| < 0.001 ∧ |(10 / 666.19 * (2 * 197.34) : ℝ) - 5.924| < 0.001 ∧
    |(10 / 666.19 * (3 * 79.545) : ℝ) - 3.582| < 0.001 ∧
    |(10 / 666.19 * (225.81 / 2 + 2 * 197.34 + 3 * 79.545 - 2 * 44.01 + 31.998 / 4) : ℝ) - 10| < 0.002 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [abs_lt] <;> constructor <;> norm_num

end

end WikiPhysics.YBCO
