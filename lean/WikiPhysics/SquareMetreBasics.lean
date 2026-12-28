import Mathlib

/-!
# Square metre — מטר רבוע

No experimental axiom: units and geometry only. All conversion factors are exact definitions.

* `square_rule`: if one length unit is k of another, its square is k² of the other's square.
* `foot`, `yard`, `acre`: exact international values. `flat`, `rain`, `pressure`, `paper`, `solar`: worked numbers.
* `a_series`: a sheet of area 1 that keeps its shape when halved has sides s, l with l² = 2s², s⁴ = 1/2, l⁴ = 2.
* `a0_rounded`: 0.841 × 1.189 differs from 1 by less than 10⁻⁴.
* `shoelace_quadrilateral`: the shoelace sum of a quadrilateral does not change when the origin moves; `plot`: the worked plot.
* `relative_error`: (1+δ)² − 1 = 2δ + δ². `perimeter_bound`: with a given perimeter no rectangle beats the square.
-/

namespace WikiPhysics.SquareMetreBasics

noncomputable section

theorem square_rule (k a b : ℝ) : (k * a) * (k * b) = k ^ 2 * (a * b) := by ring

theorem foot : (0.3048 : ℝ) ^ 2 = 0.09290304 := by norm_num
theorem yard : (3 * 0.3048 : ℝ) ^ 2 = 0.83612736 := by norm_num
theorem acre : (4046.85 : ℝ) < 43560 * 0.3048 ^ 2 ∧ (43560 : ℝ) * 0.3048 ^ 2 < 4046.86 := by constructor <;> norm_num

theorem flat : (78.9 : ℝ) < 850 * 0.3048 ^ 2 ∧ (850 : ℝ) * 0.3048 ^ 2 < 79 := by constructor <;> norm_num
theorem rain : (1000 : ℝ) * 0.020 = 20 := by norm_num
theorem pressure : (10.1 : ℝ) < 101325 / 10 ^ 4 ∧ (101325 : ℝ) / 10 ^ 4 < 10.2 := by constructor <;> norm_num

theorem a_series (s l : ℝ) (hs : 0 < s) (hl : 0 < l) (shape : l / s = s / (l / 2)) (area : s * l = 1) :
    l ^ 2 = 2 * s ^ 2 ∧ s ^ 4 = 1 / 2 ∧ l ^ 4 = 2 := by
  have h1 : l * (l / 2) = s * s := by
    have hl2 : l / 2 ≠ 0 := by positivity
    have h := (div_eq_div_iff (ne_of_gt hs) hl2).mp shape
    linarith
  have h2 : l ^ 2 = 2 * s ^ 2 := by nlinarith
  have h3 : s ^ 2 * l ^ 2 = 1 := by
    have : s ^ 2 * l ^ 2 = (s * l) ^ 2 := by ring
    rw [this, area]; norm_num
  have h4 : s ^ 4 = 1 / 2 := by
    rw [h2] at h3
    have : s ^ 2 * (2 * s ^ 2) = 2 * s ^ 4 := by ring
    linarith
  refine ⟨h2, h4, ?_⟩
  have : l ^ 4 = (l ^ 2) ^ 2 := by ring
  rw [this, h2]
  have h5 : (2 * s ^ 2) ^ 2 = 4 * s ^ 4 := by ring
  rw [h5, h4]; norm_num

theorem a0_rounded : |(0.841 : ℝ) * 1.189 - 1| < 1e-4 := by rw [abs_lt]; constructor <;> norm_num

theorem paper : (80 : ℝ) / 2 ^ 4 = 5 := by norm_num

def shoelace (x1 y1 x2 y2 x3 y3 x4 y4 : ℝ) : ℝ :=
  ((x1 * y2 - x2 * y1) + (x2 * y3 - x3 * y2) + (x3 * y4 - x4 * y3) + (x4 * y1 - x1 * y4)) / 2

theorem shoelace_quadrilateral (x1 y1 x2 y2 x3 y3 x4 y4 a b : ℝ) :
    shoelace (x1 + a) (y1 + b) (x2 + a) (y2 + b) (x3 + a) (y3 + b) (x4 + a) (y4 + b) = shoelace x1 y1 x2 y2 x3 y3 x4 y4 := by
  unfold shoelace; ring

theorem plot : shoelace 0 0 40 0 50 30 10 25 = 1075 := by unfold shoelace; norm_num

theorem relative_error (d : ℝ) : (1 + d) ^ 2 - 1 = 2 * d + d ^ 2 := by ring

theorem perimeter_bound (a b : ℝ) : a * b ≤ ((a + b) / 2) ^ 2 := by nlinarith [sq_nonneg (a - b)]

theorem solar : (1000 : ℝ) * 1.7 * 0.21 = 357 ∧ (20 : ℝ) < 1000 / (230 * 0.21) ∧ (1000 : ℝ) / (230 * 0.21) < 21 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

end

end WikiPhysics.SquareMetreBasics
