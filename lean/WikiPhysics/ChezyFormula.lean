import WikiPhysics.Basic

/-!
# Chézy formula (נוסחת שזי)

No experimental axiom: the Chézy coefficient is an empirical input, and the Manning roughness
`n = 0.015` and the channel geometry in the worked example are illustrative input numbers.

Exact checks:
* force balance in uniform flow: `ρ g A L S = τ₀ P L` gives `τ₀ = ρ g R S` with `R = A/P`;
* with turbulent wall stress `τ₀ = k ρ V²`, `V² = (g/k) R S`, i.e. `V = C √(RS)` with `C² = g/k`;
  for the Darcy form `k = f/8`, `C² = 8g/f`;
* Chézy–Manning: `(R^{1/6}/n) · R^{1/2} = R^{2/3}/n`;
* best rectangular section: `(b + 2y)² ≥ 8 b y`, with equality iff `b = 2y` (so `R = y/2`);
* worked example (b = 4 m, y = 1.5 m, R = 6/7 m, S = 0.0005, C = 64.97): `V` between 1.344 and
  1.346 m/s, `τ₀ = ρ g R S` between 4.20 and 4.21 Pa, `f = 8g/C²` between 0.0185 and 0.0187;
* wide river (q = 2 m²/s, C = 40, S = 10⁻⁴): `q² = C² y³ S` gives `y³ = 25` and `2.92 < y < 2.93` m.
-/

namespace WikiPhysics.ChezyFormula

open Real

theorem wall_stress (ρ g A L S τ₀ P : ℝ) (hP : P ≠ 0) (hL : L ≠ 0)
    (h : ρ * g * A * L * S = τ₀ * P * L) : τ₀ = ρ * g * (A / P) * S := by
  have h2 : ρ * g * A * S = τ₀ * P := mul_right_cancel₀ hL (by linear_combination h)
  calc τ₀ = τ₀ * P / P := by field_simp
    _ = ρ * g * A * S / P := by rw [h2]
    _ = ρ * g * (A / P) * S := by ring

theorem chezy_velocity (ρ g R S k V : ℝ) (hρ : ρ ≠ 0) (hk : k ≠ 0)
    (h : ρ * g * R * S = k * ρ * V ^ 2) : V ^ 2 = (g / k) * R * S := by
  have h2 : g * R * S = k * V ^ 2 := mul_left_cancel₀ hρ (by linear_combination h)
  calc V ^ 2 = k * V ^ 2 / k := by field_simp
    _ = g * R * S / k := by rw [h2]
    _ = g / k * R * S := by ring

theorem darcy_coefficient (g f : ℝ) : g / (f / 8) = 8 * g / f := by
  rw [div_div_eq_mul_div]; ring

theorem chezy_manning (R n : ℝ) (hR : 0 < R) :
    R ^ ((1 : ℝ) / 6) / n * R ^ ((1 : ℝ) / 2) = R ^ ((2 : ℝ) / 3) / n := by
  rw [div_mul_eq_mul_div, ← Real.rpow_add hR]
  norm_num

theorem best_rectangle (b y : ℝ) : 8 * b * y ≤ (b + 2 * y) ^ 2 := by
  nlinarith [sq_nonneg (b - 2 * y)]

theorem best_rectangle_eq (b y : ℝ) : (b + 2 * y) ^ 2 = 8 * b * y ↔ b = 2 * y := by
  constructor
  · intro h
    have : (b - 2 * y) ^ 2 = 0 := by linear_combination h
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    linarith
  · intro h; rw [h]; ring

theorem example_velocity :
    1.344 < 64.97 * Real.sqrt (6 / 7 * 0.0005) ∧ 64.97 * Real.sqrt (6 / 7 * 0.0005) < 1.346 := by
  have s1 : (0.020701 : ℝ) < Real.sqrt (6 / 7 * 0.0005) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have s2 : Real.sqrt (6 / 7 * 0.0005) < 0.020703 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> linarith

theorem example_stress :
    (4.20 : ℝ) < 1000 * 9.81 * (6 / 7) * 0.0005 ∧ (1000 : ℝ) * 9.81 * (6 / 7) * 0.0005 < 4.21 := by
  constructor <;> norm_num

theorem example_friction : (0.0185 : ℝ) < 8 * 9.81 / 64.97 ^ 2 ∧ 8 * 9.81 / (64.97 : ℝ) ^ 2 < 0.0187 := by
  constructor <;> norm_num

theorem wide_river_depth (y : ℝ) (hy : 0 < y) (h : (2 : ℝ) ^ 2 = 40 ^ 2 * y ^ 3 * 1e-4) :
    y ^ 3 = 25 ∧ 2.92 < y ∧ y < 2.93 := by
  have h3 : y ^ 3 = 25 := by norm_num at h; linarith
  refine ⟨h3, ?_, ?_⟩
  · by_contra hc
    push_neg at hc
    have : y ^ 3 ≤ 2.92 ^ 3 := by
      apply pow_le_pow_left₀ hy.le hc
    norm_num at this; linarith
  · by_contra hc
    push_neg at hc
    have : 2.93 ^ 3 ≤ y ^ 3 := by
      apply pow_le_pow_left₀ (by norm_num) hc
    norm_num at this; linarith

end WikiPhysics.ChezyFormula
