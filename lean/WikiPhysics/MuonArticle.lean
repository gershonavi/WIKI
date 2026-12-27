import Mathlib

/-!
# Muon — מיואון

* Measured (axioms with published bars): the lifetime τ = 2.1969811(22) μs; the Frisch–Smith (1963)
  time-dilation factor 8.8 ± 0.8; the 2025 white-paper value a_μ = 116592033(62)·10⁻¹¹ and the 2025
  Fermilab value 116592070.5(14.8)·10⁻¹¹.
* `tree_level_bounds`: ħ·192π³/(G_F² m⁵) is between 2.1870 and 2.1875 μs, with G_F and m entered as plain
  numbers. `tree_level_outside_error_bar`: it misses the measured lifetime by far more than the bar;
  `corrected_within_one_permille`: divided by the two correction factors 0.99981·0.99580 it agrees to
  0.002 μs. That tolerance is ours, and the correction factors are inputs, not derived here.
  Note that G_F is in practice extracted from this same lifetime, so this is a consistency check.
* `frisch_smith_within_error_bar`: the mean of the predicted γ at the top (v = 0.9952c) and at sea level
  (v = 0.9889c) lies in 8.8 ± 0.8.
* `g_minus_two_consistent`: the difference experiment − theory is smaller than the sum of the two bars.
* `endpoint`, `michel_norm`, `michel_mean`, `muonic_hydrogen`, `magic_gamma`: the worked examples.
Not checked: the exponential survival fractions, and the derivation of the decay rate.
-/

namespace WikiPhysics.MuonArticle

noncomputable section

open Real

/-- Muon lifetime in μs. -/
axiom tauMu : ℝ
axiom tauMu_bar : 2.1969811 - 0.0000022 ≤ tauMu ∧ tauMu ≤ 2.1969811 + 0.0000022

/-- ħ/(G_F² m⁵/192π³) in μs: ħ in GeV·s, m in GeV, G_F in GeV⁻². -/
def K0 : ℝ := 6.582119569e-25 * 1000000 * 192 / ((1.1663788e-5) ^ 2 * 0.1056583755 ^ 5)

def tau0 : ℝ := K0 * π ^ 3

theorem tree_level_bounds : 2.1870 < tau0 ∧ tau0 < 2.1875 := by
  have p1 : (3.1415 : ℝ) < π := by have := Real.pi_gt_d4; linarith
  have p2 : π < 3.1416 := Real.pi_lt_d4
  have c1 : (3.1415 : ℝ) ^ 3 < π ^ 3 := pow_lt_pow_left₀ p1 (by norm_num) (by norm_num)
  have c2 : π ^ 3 < (3.1416 : ℝ) ^ 3 := pow_lt_pow_left₀ p2 (by linarith) (by norm_num)
  have k1 : (0.070543 : ℝ) < K0 := by
    unfold K0; norm_num
  have k2 : K0 < (0.070547 : ℝ) := by
    unfold K0; norm_num
  unfold tau0
  have q : (0 : ℝ) < π ^ 3 := by positivity
  constructor
  · calc (2.1870 : ℝ) < 0.070543 * 3.1415 ^ 3 := by norm_num
      _ < K0 * π ^ 3 := by
        apply mul_lt_mul k1 c1.le (by norm_num) (by linarith)
  · calc K0 * π ^ 3 < 0.070547 * 3.1416 ^ 3 := by
          apply mul_lt_mul k2 c2.le q (by norm_num)
      _ < 2.1875 := by norm_num

theorem tree_level_outside_error_bar : tau0 < 2.1969811 - 0.0000022 ∧ tau0 < tauMu - 0.009 := by
  have := tree_level_bounds.2
  have := tauMu_bar.1
  constructor <;> linarith

theorem corrected_within_one_permille : |tau0 / (0.99981 * 0.99580) - tauMu| < 0.002 := by
  obtain ⟨a, b⟩ := tree_level_bounds
  obtain ⟨c, d⟩ := tauMu_bar
  have e : tau0 / (0.99981 * 0.99580) = tau0 * (1 / (0.99981 * 0.99580)) := by ring
  have f1 : (1.00440 : ℝ) < 1 / (0.99981 * 0.99580) := by norm_num
  have f2 : 1 / (0.99981 * 0.99580) < (1.00442 : ℝ) := by norm_num
  rw [e, abs_lt]
  constructor <;> nlinarith

/-- Frisch–Smith time-dilation factor. -/
axiom dilation : ℝ
axiom dilation_bar : 8.8 - 0.8 ≤ dilation ∧ dilation ≤ 8.8 + 0.8

theorem frisch_smith_within_error_bar :
    8.8 - 0.8 ≤ (1 / Real.sqrt (1 - 0.9952 ^ 2) + 1 / Real.sqrt (1 - 0.9889 ^ 2)) / 2 ∧
      (1 / Real.sqrt (1 - 0.9952 ^ 2) + 1 / Real.sqrt (1 - 0.9889 ^ 2)) / 2 ≤ 8.8 + 0.8 := by
  have s1 : (0.0978 : ℝ) < Real.sqrt (1 - 0.9952 ^ 2) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have s2 : Real.sqrt (1 - 0.9952 ^ 2) < 0.0980 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have t1 : (0.1485 : ℝ) < Real.sqrt (1 - 0.9889 ^ 2) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have t2 : Real.sqrt (1 - 0.9889 ^ 2) < 0.1487 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have a1 : (10.2 : ℝ) < 1 / Real.sqrt (1 - 0.9952 ^ 2) := by
    rw [lt_div_iff₀ (by linarith)]; linarith
  have a2 : 1 / Real.sqrt (1 - 0.9952 ^ 2) < (10.3 : ℝ) := by
    rw [div_lt_iff₀ (by linarith)]; linarith
  have b1 : (6.7 : ℝ) < 1 / Real.sqrt (1 - 0.9889 ^ 2) := by
    rw [lt_div_iff₀ (by linarith)]; linarith
  have b2 : 1 / Real.sqrt (1 - 0.9889 ^ 2) < (6.8 : ℝ) := by
    rw [div_lt_iff₀ (by linarith)]; linarith
  constructor <;> linarith

/-- a_μ in units of 10⁻¹¹: experiment and theory (2025). -/
axiom aExp : ℝ
axiom aExp_bar : 116592070.5 - 14.8 ≤ aExp ∧ aExp ≤ 116592070.5 + 14.8
axiom aTh : ℝ
axiom aTh_bar : 116592033 - 62 ≤ aTh ∧ aTh ≤ 116592033 + 62

theorem g_minus_two_consistent :
    |(116592070.5 : ℝ) - 116592033| < 14.8 + 62 ∧ |aExp - aTh| < 115 := by
  obtain ⟨a, b⟩ := aExp_bar
  obtain ⟨c, d⟩ := aTh_bar
  constructor
  · rw [abs_lt]; constructor <;> norm_num
  · rw [abs_lt]; constructor <;> linarith

/-- (M − E)² = E² − m² gives the endpoint. -/
theorem endpoint (M m E : ℝ) (hM : M ≠ 0) (h : (M - E) ^ 2 = E ^ 2 - m ^ 2) :
    E = (M ^ 2 + m ^ 2) / (2 * M) := by
  rw [eq_div_iff (by simpa using hM)]; nlinarith

theorem endpoint_value :
    (52.82 : ℝ) < (105.658 ^ 2 + 0.511 ^ 2) / (2 * 105.658) ∧
      (105.658 ^ 2 + 0.511 ^ 2) / (2 * 105.658) < (52.84 : ℝ) := by
  constructor <;> norm_num

theorem michel_norm : ∫ x in (0 : ℝ)..1, (6 * x ^ 2 - 4 * x ^ 3) = 1 := by
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [intervalIntegral.integral_const_mul, integral_pow]
  norm_num

theorem michel_mean : ∫ x in (0 : ℝ)..1, (6 * x ^ 3 - 4 * x ^ 4) = 0.7 := by
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [intervalIntegral.integral_const_mul, integral_pow]
  norm_num

theorem muonic_hydrogen :
    (185.84 : ℝ) < 206.768 * 1836.15 / (206.768 + 1836.15) ∧
      206.768 * 1836.15 / (206.768 + 1836.15) < (185.85 : ℝ) ∧
      (0.2847 : ℝ) < 52.918 / 185.84 ∧ 52.918 / 185.84 < (0.2848 : ℝ) ∧
      (2528 : ℝ) < 13.6057 * 185.84 ∧ (3 / 4 : ℝ) * (13.6057 * 185.84) < 1896.5 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- The electric-field term a − 1/(γ²−1) vanishes for γ² = 1 + 1/a. -/
theorem magic_gamma (a g : ℝ) (ha : a ≠ 0) (hg : g ^ 2 = 1 + 1 / a) : a - 1 / (g ^ 2 - 1) = 0 := by
  rw [hg]; simp

theorem magic_gamma_value :
    (29.30 : ℝ) ^ 2 < 1 + 1 / 0.00116592 ∧ 1 + 1 / 0.00116592 < (29.31 : ℝ) ^ 2 := by
  constructor <;> norm_num

theorem mass_ratio_squared : (42752 : ℝ) < 206.768 ^ 2 ∧ (206.768 : ℝ) ^ 2 < 42754 := by
  constructor <;> norm_num

end

end WikiPhysics.MuonArticle
