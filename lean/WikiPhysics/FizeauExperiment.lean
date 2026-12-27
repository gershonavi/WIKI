import WikiPhysics.Basic

/-!
# Fizeau experiment (ניסוי פיזו)

Checks of the worked examples of the article.

* **Relativistic velocity addition** of `c/n` and `v`: the identity
  `(c/n + v(1 − 1/n²))(1 + v/(nc)) − v²(1 − 1/n²)/(nc) = c/n + v` (symbolic), which after division
  by `1 + v/(nc)` shows that to first order in `v` the light is dragged with Fresnel's
  coefficient `1 − 1/n²`.
* **Fizeau 1851 numbers** (tube length `1.4875 m`, water speed `7.059 m/s`, effective wavelength
  `526 nm`, `n = 1.333`; our quoted inputs): expected fringe shift
  `4 L n² f v/(λ c)` between 0.20 and 0.21 with Fresnel drag, between 0.47 and 0.48 with full drag.
* **Fresnel coefficient for water** `1 − 1/1.333²` between 0.437 and 0.438.

**Experimental axiom**: the drag coefficient measured by Michelson and Morley (1886) in water,
`0.434 ± 0.02` (value and bar as quoted from memory). Fresnel's coefficient lies within the bar
(`fresnel_within_error_bar`); full drag (1) and no drag (0) lie outside.
-/

namespace WikiPhysics.FizeauExperiment

open WikiPhysics

/-- The key step: `w (1 + v/(nc)) − f v²/(nc) = c/n + v` with `w = c/n + f v`, `f = 1 − 1/n²`;
dividing by `1 + v/(nc)` gives the exact identity for the relativistic sum. -/
theorem velocity_addition_key (c n v : ℝ) (hc : c ≠ 0) (hn : n ≠ 0) :
    (c / n + v * (1 - 1 / n ^ 2)) * (1 + v / (n * c)) - v ^ 2 * (1 - 1 / n ^ 2) / (n * c) = c / n + v := by
  first | (field_simp; ring) | field_simp

noncomputable def fringe (f : ℝ) : ℝ := 4 * 1.4875 * 1.333 ^ 2 * f * 7.059 / (5.26e-7 * c)

theorem fringe_fresnel : 0.20 < fringe (1 - 1 / 1.333 ^ 2) ∧ fringe (1 - 1 / 1.333 ^ 2) < 0.21 := by
  unfold fringe c; constructor <;> norm_num

theorem fringe_full : 0.47 < fringe 1 ∧ fringe 1 < 0.48 := by
  unfold fringe c; constructor <;> norm_num

theorem fresnel_water : 0.437 < (1 : ℝ) - 1 / 1.333 ^ 2 ∧ (1 : ℝ) - 1 / 1.333 ^ 2 < 0.438 := by
  constructor <;> norm_num

axiom dragMM : ℝ
/-- `0.434 ± 0.02`. -/
axiom dragMM_bar : (pm 0.434 0.02).mem dragMM

theorem fresnel_within_error_bar : (pm 0.434 0.02).mem (1 - 1 / 1.333 ^ 2) := by
  unfold pm Bar.mem; constructor <;> norm_num

theorem full_drag_outside_error_bar : ¬ (pm 0.434 0.02).mem 1 := by
  unfold pm Bar.mem; norm_num

theorem no_drag_outside_error_bar : ¬ (pm 0.434 0.02).mem 0 := by
  unfold pm Bar.mem; norm_num

end WikiPhysics.FizeauExperiment
