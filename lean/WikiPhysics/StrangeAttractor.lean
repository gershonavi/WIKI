import WikiPhysics.Basic

/-!
# Strange attractor (מושך מוזר)

Checks of the derivations and worked numbers in the article.

Exact statements:
* baker map: `n` steps leave `2^n` strips of height `3^{-n}`, total area `(2/3)^n`, which tends to zero; covering with
  boxes of side `3^{-n}` takes `2^n·3^n = 6^n` boxes, so the dimension is `log 6/log 3 = 1 + log 2/log 3`;
* `henon_jacobian`: the Hénon Jacobian determinant is `-b`; `henon_fixed_point`, `henon_saddle`;
* `lorenz_divergence`, `lorenz_fixed_points`.

Experiment (one axiom, a numerical experiment):
* `D_henon` with `D_henon_bar`: box-counting dimension of the Hénon attractor `1.261 ± 0.003` (Russell, Hanson, Ott 1980;
  the bar is **published**).
* `kaplan_yorke_within_error_bar`: the Kaplan–Yorke formula with the Lyapunov exponent `0.4193` (**our** numerical value,
  two million iterates) and the exact sum of exponents `log 0.3` lands inside the bar.
* `curve_outside_error_bar`: dimension 1 (an ordinary curve) is excluded, and so is 2.

Not checked here: existence of the attractors, the values of the Lyapunov exponents, the Kaplan–Yorke conjecture itself.
-/

namespace WikiPhysics.StrangeAttractor

noncomputable section

open Real

/-! ## Baker map -/

theorem strips_area (n : ℕ) : (2 : ℝ) ^ n * (1 / 3) ^ n = (2 / 3) ^ n := by
  rw [← mul_pow]; norm_num

theorem area_vanishes : Filter.Tendsto (fun n : ℕ => ((2 : ℝ) / 3) ^ n) Filter.atTop (nhds 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

theorem box_dimension (n : ℕ) (hn : n ≠ 0) :
    log ((6 : ℝ) ^ n) / log ((3 : ℝ) ^ n) = 1 + log 2 / log 3 := by
  have h3 : log (3 : ℝ) ≠ 0 := (log_pos (by norm_num)).ne'
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have h6 : log (6 : ℝ) = log 2 + log 3 := by
    rw [← log_mul (by norm_num) (by norm_num)]; norm_num
  rw [log_pow, log_pow, mul_div_mul_left _ _ hn', h6, add_div, div_self h3, add_comm]

theorem cantor_dimension : (0.63 : ℝ) < log 2 / log 3 ∧ log 2 / log 3 < (0.631 : ℝ) := by
  have h3 : 0 < log (3 : ℝ) := log_pos (by norm_num)
  have a : log ((3 : ℝ) ^ 63) < log ((2 : ℝ) ^ 100) := log_lt_log (by norm_num) (by norm_num)
  have b : log ((2 : ℝ) ^ 84) < log ((3 : ℝ) ^ 53) := log_lt_log (by norm_num) (by norm_num)
  rw [log_pow, log_pow] at a b
  push_cast at a b
  constructor
  · rw [lt_div_iff₀ h3]; linarith
  · rw [div_lt_iff₀ h3]; linarith

/-- doubling: an error of `2^{-20}` in the horizontal coordinate reaches 1 after 20 steps. -/
theorem baker_error : (2 : ℝ) ^ 20 * (1 / 2 ^ 20) = 1 := by norm_num

/-! ## Hénon map -/

theorem henon_jacobian (a b x : ℝ) : !![-2 * a * x, 1; b, 0].det = -b := by
  rw [Matrix.det_fin_two_of]; ring

/-- positive fixed point for `a = 1.4`, `b = 0.3`. -/
def xs : ℝ := (-0.7 + sqrt 6.09) / 2.8

theorem henon_fixed_point : 1 - 1.4 * xs ^ 2 + 0.3 * xs = xs := by
  have h : sqrt 6.09 ^ 2 = (6.09 : ℝ) := sq_sqrt (by norm_num)
  unfold xs
  linear_combination (-1.4 / 2.8 ^ 2 : ℝ) * h

theorem xs_value : (0.6313 : ℝ) < xs ∧ xs < (0.6314 : ℝ) := by
  have s1 : (2.4677 : ℝ) < sqrt 6.09 := by rw [lt_sqrt (by norm_num)]; norm_num
  have s2 : sqrt 6.09 < (2.4679 : ℝ) := by rw [sqrt_lt' (by norm_num)]; norm_num
  unfold xs
  generalize sqrt (6.09 : ℝ) = s at s1 s2 ⊢
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith

/-- the characteristic polynomial `m² + 2.8 x m - 0.3` changes sign in `(-1.93, -1.92)` and `(0.15, 0.16)`: a saddle. -/
theorem henon_saddle :
    0 < (-1.93 : ℝ) ^ 2 + 2.8 * xs * (-1.93) - 0.3 ∧ (-1.92 : ℝ) ^ 2 + 2.8 * xs * (-1.92) - 0.3 < 0 ∧
    (0.15 : ℝ) ^ 2 + 2.8 * xs * 0.15 - 0.3 < 0 ∧ 0 < (0.16 : ℝ) ^ 2 + 2.8 * xs * 0.16 - 0.3 := by
  obtain ⟨h1, h2⟩ := xs_value
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- `1.17 < log (10/3) < 1.205`; the area shrinks by `0.3` per step. -/
theorem log_bounds : (1.17 : ℝ) < log (10 / 3) ∧ log (10 / 3) < (1.205 : ℝ) := by
  have e1 := exp_one_gt_d9; have e2 := exp_one_lt_d9
  have hp := exp_pos 1
  have a : exp 1 ^ 117 < ((10 : ℝ) / 3) ^ 100 :=
    lt_trans (pow_lt_pow_left₀ e2 hp.le (by norm_num)) (by norm_num)
  have b : ((10 : ℝ) / 3) ^ 200 < exp 1 ^ 241 :=
    lt_trans (by norm_num) (pow_lt_pow_left₀ e1 (by norm_num) (by norm_num))
  have a' := log_lt_log (pow_pos hp 117) a
  have b' := log_lt_log (by positivity) b
  rw [log_pow, log_pow, log_exp] at a' b'
  push_cast at a' b'
  constructor <;> linarith

/-- Kaplan–Yorke dimension of a plane map with exponents `l > 0` and `-(l + s)`. -/
def dKY (l s : ℝ) : ℝ := 1 + l / (l + s)

axiom D_henon : ℝ
axiom D_henon_bar : (pm 1.261 0.003).mem D_henon

theorem kaplan_yorke_within_error_bar : (pm 1.261 0.003).mem (dKY 0.4193 (log (10 / 3))) := by
  obtain ⟨h1, h2⟩ := log_bounds
  have hs : 0 < 0.4193 + log (10 / 3) := by linarith
  have a : (0.258 : ℝ) ≤ 0.4193 / (0.4193 + log (10 / 3)) := by
    rw [le_div_iff₀ hs]; linarith
  have b : 0.4193 / (0.4193 + log (10 / 3)) ≤ (0.264 : ℝ) := by
    rw [div_le_iff₀ hs]; linarith
  constructor
  · show (1.261 - 0.003 : ℝ) ≤ dKY _ _
    unfold dKY; linarith
  · show dKY _ _ ≤ (1.261 + 0.003 : ℝ)
    unfold dKY; linarith

theorem curve_outside_error_bar : 1 < D_henon ∧ D_henon < 2 := by
  have h1 : (1.261 - 0.003 : ℝ) ≤ D_henon := D_henon_bar.1
  have h2 : D_henon ≤ (1.261 + 0.003 : ℝ) := D_henon_bar.2
  constructor <;> linarith

/-! ## Lorenz system -/

theorem lorenz_divergence : (-10 - 1 - 8 / 3 : ℝ) = -(41 / 3) := by norm_num

theorem lorenz_fixed_points (x : ℝ) (hx : x ^ 2 = 72) :
    10 * (x - x) = 0 ∧ x * (28 - 27) - x = 0 ∧ x * x - 8 / 3 * 27 = 0 := by
  refine ⟨by ring, by ring, ?_⟩
  linarith [sq x]

theorem lorenz_dimension : (2.062 : ℝ) < 2 + 0.906 / 14.572 ∧ (2 + 0.906 / 14.572 : ℝ) < (2.063 : ℝ) ∧
    (0.906 + 0 - 14.572 : ℝ) < -13.66 := by norm_num

end

end WikiPhysics.StrangeAttractor
