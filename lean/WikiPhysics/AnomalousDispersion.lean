import WikiPhysics.Basic

/-!
# Anomalous dispersion (נפיצה אנומלית)

Experimental axiom: the ratio of the sodium D₂ and D₁ absorption oscillator
strengths, `f(D₂)/f(D₁) = 0.6405/0.3199 = 2.002`, with **our** bar `± 0.02`.
Theory: in LS coupling with a common radial matrix element, the ratio is the
ratio of upper-level degeneracies `(2·3/2+1)/(2·1/2+1) = 2`
(`ls_ratio_within_error_bar`).

Lorentz-model checks:
* `dispersion_bound`: for `γ > 0`, `Δ/(Δ² + γ²/4) ≤ 1/γ`, with equality at
  `Δ = γ/2` (`dispersion_max_attained`): the extreme of `n − 1` is `ω_p²/(4ω₀γ)`;
* `anomalous_iff`: the derivative numerator `γ²/4 − Δ²` is positive exactly
  for `|Δ| < γ/2` (the anomalous region is the absorption FWHM);
* `sodium_extreme`: with `ω_p² = 2.0385e21`, `ω₀ = 3.19805e15`,
  `γ = 6.15438e7` (inputs), `(n−1)_max ∈ (2.58e-3, 2.60e-3)`;
* `group_index_center`: `1 − ω_p²/γ² < −5e5`.
-/

namespace WikiPhysics.AnomalousDispersion

/-- Measured ratio f(D₂)/f(D₁), with our ±0.02 bar. -/
axiom fRatio : ℝ
axiom fRatio_bounds : 1.98 ≤ fRatio ∧ fRatio ≤ 2.02

/-- LS-coupling prediction: ratio of upper-level degeneracies 2J'+1. -/
noncomputable def lsRatio : ℝ := (2 * (3 / 2) + 1) / (2 * (1 / 2) + 1)

theorem lsRatio_eq : lsRatio = 2 := by unfold lsRatio; norm_num

theorem ls_ratio_within_error_bar : |lsRatio - fRatio| ≤ 0.02 := by
  rw [lsRatio_eq]; have := fRatio_bounds; rw [abs_le]; constructor <;> linarith

theorem dispersion_bound (Δ γ : ℝ) (hγ : 0 < γ) :
    Δ / (Δ ^ 2 + γ ^ 2 / 4) ≤ 1 / γ := by
  have hd : 0 < Δ ^ 2 + γ ^ 2 / 4 := by positivity
  rw [div_le_div_iff₀ hd hγ]
  nlinarith [sq_nonneg (Δ - γ / 2)]

theorem dispersion_max_attained (γ : ℝ) (hγ : 0 < γ) :
    (γ / 2) / ((γ / 2) ^ 2 + γ ^ 2 / 4) = 1 / γ := by
  have : γ ≠ 0 := ne_of_gt hγ
  field_simp; ring

theorem anomalous_iff (Δ γ : ℝ) (hγ : 0 < γ) :
    0 < γ ^ 2 / 4 - Δ ^ 2 ↔ |Δ| < γ / 2 := by
  have h2 : (0 : ℝ) ≤ γ / 2 := by linarith
  constructor
  · intro h
    apply abs_lt_of_sq_lt_sq _ h2
    nlinarith
  · intro h
    have h0 := abs_nonneg Δ
    have hs : |Δ| ^ 2 < (γ / 2) ^ 2 := by nlinarith
    rw [sq_abs] at hs
    nlinarith

def wp2 : ℝ := 2.0385e21
def w0 : ℝ := 3.19805e15
def γ0 : ℝ := 6.15438e7

theorem sodium_extreme : 2.58e-3 < wp2 / (4 * w0 * γ0) ∧ wp2 / (4 * w0 * γ0) < 2.60e-3 := by
  unfold wp2 w0 γ0
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

theorem group_index_center : 1 - wp2 / γ0 ^ 2 < -5e5 := by
  unfold wp2 γ0
  have : (5e5 + 1 : ℝ) < 2.0385e21 / (6.15438e7) ^ 2 := by
    rw [lt_div_iff₀ (by norm_num)]; norm_num
  linarith

end WikiPhysics.AnomalousDispersion
