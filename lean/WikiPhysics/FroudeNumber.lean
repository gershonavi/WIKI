import WikiPhysics.Basic

/-!
# Froude number — מספר פראוד

* No experimental axiom: algebra of the definitions and examples with given numbers (g = 9.81).
* `force_ratio`: ρv²L²/(ρL³g) = v²/(gL).
* `critical_energy`: with q² = g y_c³, E(y_c) = 3/2 y_c. `critical_is_min`: E(y) ≥ 3/2 y_c for every y > 0.
* `jump_quadratic`: momentum balance gives r² + r − 2Fr² = 0. `belanger`: the closed formula solves it.
* `dam`: the numbers of the example. `model_force`: forces scale as s³ at equal Froude number.
* `yacht`: hull speed squared for 10 m, using v² = gL/(2π). `walking`, `walking_moon`, `child`, `drum`.
* Not checked: the walk-run threshold 0.5, which is an approximate observation.
-/

namespace WikiPhysics.FroudeNumber

noncomputable section

theorem force_ratio (ρ v L g : ℝ) (h1 : ρ ≠ 0) (h2 : L ≠ 0) (h3 : g ≠ 0) :
    ρ * v ^ 2 * L ^ 2 / (ρ * L ^ 3 * g) = v ^ 2 / (g * L) := by
  rw [div_eq_div_iff (by positivity) (by positivity)]; ring

theorem critical_energy (yc g : ℝ) (h1 : 0 < yc) (h2 : 0 < g) :
    yc + g * yc ^ 3 / (2 * g * yc ^ 2) = 3 / 2 * yc := by
  have : g * yc ^ 3 / (2 * g * yc ^ 2) = yc / 2 := by
    rw [div_eq_div_iff (by positivity) (by norm_num)]; ring
  rw [this]; ring

theorem critical_is_min (y yc : ℝ) (h1 : 0 < y) (h2 : 0 < yc) :
    3 / 2 * yc ≤ y + yc ^ 3 / (2 * y ^ 2) := by
  have h3 : y + yc ^ 3 / (2 * y ^ 2) - 3 / 2 * yc = (y - yc) ^ 2 * (2 * y + yc) / (2 * y ^ 2) := by
    have : y ≠ 0 := h1.ne'
    field_simp
    ring
  have h4 : 0 ≤ (y - yc) ^ 2 * (2 * y + yc) / (2 * y ^ 2) := by positivity
  linarith

theorem jump_quadratic (g q y1 r F : ℝ) (h1 : 0 < y1) (h2 : 0 < g) (hF : q ^ 2 = F ^ 2 * (g * y1 ^ 3))
    (h : 1 / 2 * g * y1 * (r * y1) * (y1 + r * y1) = q ^ 2) : r ^ 2 + r - 2 * F ^ 2 = 0 := by
  have h3 : g * y1 ^ 3 * (r ^ 2 + r - 2 * F ^ 2) = 0 := by linear_combination 2 * h + 2 * hF
  have h4 : g * y1 ^ 3 ≠ 0 := by positivity
  exact (mul_eq_zero.mp h3).resolve_left h4

theorem belanger (F : ℝ) : ((-1 + Real.sqrt (1 + 8 * F ^ 2)) / 2) ^ 2
    + (-1 + Real.sqrt (1 + 8 * F ^ 2)) / 2 - 2 * F ^ 2 = 0 := by
  have h : Real.sqrt (1 + 8 * F ^ 2) ^ 2 = 1 + 8 * F ^ 2 := Real.sq_sqrt (by positivity)
  linear_combination (1 / 4) * h

theorem dam_froude : (9.98 : ℝ) < 7 ^ 2 / (9.81 * 0.5) ∧ 7 ^ 2 / (9.81 * 0.5) < (10 : ℝ) := by
  constructor <;> norm_num

theorem dam_loss : (0.83 : ℝ) < (0.5 + 7 ^ 2 / 19.62) - (2 + 1.75 ^ 2 / 19.62) ∧
    (0.5 + 7 ^ 2 / 19.62) - (2 + 1.75 ^ 2 / 19.62) < (0.85 : ℝ) := by constructor <;> norm_num

theorem model_force (ρ v L s : ℝ) (hs : 0 ≤ s) :
    ρ * (Real.sqrt s * v) ^ 2 * (s * L) ^ 2 = s ^ 3 * (ρ * v ^ 2 * L ^ 2) := by
  have h := Real.sq_sqrt hs
  linear_combination ρ * v ^ 2 * s ^ 2 * L ^ 2 * h

theorem yacht : (3.94 : ℝ) ^ 2 < 9.81 * 10 / (2 * Real.pi) ∧ 9.81 * 10 / (2 * Real.pi) < (3.96 : ℝ) ^ 2 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have hp : (0 : ℝ) < 2 * Real.pi := by positivity
  constructor
  · rw [lt_div_iff₀ hp]; norm_num at *; linarith
  · rw [div_lt_iff₀ hp]; norm_num at *; linarith

theorem walking : (2.97 : ℝ) ^ 2 < 9.81 * 0.9 ∧ 9.81 * 0.9 < (2.98 : ℝ) ^ 2 := by constructor <;> norm_num

theorem walking_moon : (1.2 : ℝ) ^ 2 < 1.62 * 0.9 ∧ 1.62 * 0.9 < (1.21 : ℝ) ^ 2 := by constructor <;> norm_num

theorem child : (1.56 : ℝ) ^ 2 < 0.5 * (9.81 * 0.5) ∧ 0.5 * (9.81 * 0.5) < (1.57 : ℝ) ^ 2 := by
  constructor <;> norm_num

theorem drum : (402 : ℝ) < 125.66 ^ 2 * 0.25 / 9.81 ∧ 125.66 ^ 2 * 0.25 / 9.81 < (403 : ℝ) := by
  constructor <;> norm_num

end

end WikiPhysics.FroudeNumber
