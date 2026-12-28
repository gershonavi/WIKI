import WikiPhysics.Basic

/-!
# Eddington experiment (ניסוי אדינגטון)

Exact statements:
* `einstein_value`: `4GM/(R c²)` lies between 1.74 and 1.76 arcsec, twice the Newtonian `2GM/(R c²)`;
* `two_stars`: the two-star example separates scale and deflection; `least_squares`: `(a·x² sums)` minimum condition;
* `refit`: the seven stars of the Sobral 4-inch plates, printed in the 1920 report, give λ between 1.119 and 1.120,
  that is 1.96 arcsec at the limb.

Experiment (axioms, Dyson, Eddington, Davidson, Phil. Trans. A 220, 291, 1920):
* `sobral` = 1.98, `principe` = 1.61 arcsec. The published probable errors 0.12 and 0.30 are converted to standard errors
  0.18 and 0.45; the bars used here are **two standard errors** (our choice): ±0.36 and ±0.90.
* `einstein_within_error_bar`: 1.75 lies in both bars; `newton_outside_error_bar`: 0.875 lies below the Sobral bar;
  `principe_alone`: the Principe bar at two standard errors does not exclude Newton (at one it does).

The sums use the table as read from a scan; the sign of one small number (star 6, right ascension) is uncertain and changes
λ by 0.003. The later results quoted in the article (1922, 1979, 2004) are from memory.
-/

namespace WikiPhysics.EddingtonExperiment

noncomputable section

/-- GM of the Sun in m³/s², radius in m; result in arcsec -/
def newton : ℝ := 2 * 1.32712e20 / (6.957e8 * 299792458 ^ 2) * 206265
def einstein : ℝ := 4 * 1.32712e20 / (6.957e8 * 299792458 ^ 2) * 206265

theorem einstein_value : (1.75 : ℝ) < einstein ∧ einstein < (1.76 : ℝ) := by
  unfold einstein; constructor <;> norm_num

theorem half : einstein = 2 * newton := by unfold einstein newton; ring

theorem newton_value : newton < (0.88 : ℝ) := by
  linarith [half, einstein_value.2]

/-- shifts 0.90 at 2 radii and 0.38 at 6 radii: `k r + a/r` -/
theorem two_stars (k a : ℝ) (h1 : 2 * k + a / 2 = 0.90) (h2 : 6 * k + a / 6 = 0.38) : a = 1.74 ∧ k = 0.015 := by
  constructor <;> linarith

/-- the best factor `lam` minimises `lam² C - 2 lam O` -/
theorem least_squares (O C lam : ℝ) (hC : 0 < C) : -(O ^ 2 / C) ≤ lam ^ 2 * C - 2 * lam * O := by
  have h : 0 ≤ (lam * C - O) ^ 2 / C := by positivity
  have e : (lam * C - O) ^ 2 / C = lam ^ 2 * C - 2 * lam * O + O ^ 2 / C := by field_simp; ring
  linarith

/-- observed · calculated, seven stars (right ascension, declination) -/
def O7 : ℝ := (-0.19) * (-0.32) + 0.16 * 0.02 + ((-0.29) * (-0.31) + (-0.46) * (-0.43)) + ((-0.11) * (-0.10) + 0.83 * 0.74)
  + ((-0.20) * (-0.12) + 1.00 * 0.87) + (0.10 * 0.04 + 0.57 * 0.40) + ((-0.08) * 0.09 + 0.35 * 0.32)
  + (0.95 * 0.85 + (-0.27) * (-0.09))
/-- calculated · calculated -/
def C7 : ℝ := 0.32 ^ 2 + 0.02 ^ 2 + (0.31 ^ 2 + 0.43 ^ 2) + (0.10 ^ 2 + 0.74 ^ 2) + (0.12 ^ 2 + 0.87 ^ 2)
  + (0.04 ^ 2 + 0.40 ^ 2) + (0.09 ^ 2 + 0.32 ^ 2) + (0.85 ^ 2 + 0.09 ^ 2)

theorem refit : (1.119 : ℝ) < O7 / C7 ∧ O7 / C7 < (1.120 : ℝ) ∧ (1.95 : ℝ) < 1.75 * 1.119 ∧
    (1.75 * 1.120 : ℝ) < (1.97 : ℝ) := by
  unfold O7 C7
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-! ## Results -/

axiom sobral : ℝ
axiom sobral_bar : (pm 1.98 0.36).mem sobral
axiom principe : ℝ
axiom principe_bar : (pm 1.61 0.90).mem principe

theorem einstein_within_error_bar : (pm 1.98 0.36).mem einstein ∧ (pm 1.61 0.90).mem einstein := by
  obtain ⟨h1, h2⟩ := einstein_value
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · show (1.98 - 0.36 : ℝ) ≤ einstein
    linarith
  · show einstein ≤ (1.98 + 0.36 : ℝ)
    linarith
  · show (1.61 - 0.90 : ℝ) ≤ einstein
    linarith
  · show einstein ≤ (1.61 + 0.90 : ℝ)
    linarith

theorem newton_outside_error_bar : newton < sobral := by
  have h : (1.98 - 0.36 : ℝ) ≤ sobral := sobral_bar.1
  linarith [newton_value]

/-- Principe alone: Newton is outside one standard error (0.45) but inside two (0.90) -/
theorem principe_alone : (0.88 : ℝ) < 1.61 - 0.45 ∧ (1.61 - 0.90 : ℝ) < 0.87 := by norm_num

/-- weighted mean of the two results and its standard error -/
theorem mean : (1.92 : ℝ) < (1.98 / 0.18 ^ 2 + 1.61 / 0.45 ^ 2) / (1 / 0.18 ^ 2 + 1 / 0.45 ^ 2) ∧
    ((1.98 / 0.18 ^ 2 + 1.61 / 0.45 ^ 2) / (1 / 0.18 ^ 2 + 1 / 0.45 ^ 2) : ℝ) < (1.93 : ℝ) := by
  constructor <;> norm_num

end

end WikiPhysics.EddingtonExperiment
