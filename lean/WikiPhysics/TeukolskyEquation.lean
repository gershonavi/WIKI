import WikiPhysics.Basic

/-!
# Teukolsky equation (משוואת טויקולסקי)

**No experimental axiom.** The article is about the structure of a linear wave equation
on the Kerr background; the quasinormal-mode values it quotes (Mω = 0.37367 − 0.08896 i)
are numerical solutions, not measurements, and are used only as inputs to arithmetic.
Proved here:
* the horizons `r± = M ± √(M² − a²)` are roots of `Δ = r² − 2Mr + a²`;
* at the outer horizon `r₊² + a² = 2 M r₊`, hence `K(r₊) = (r₊² + a²)ω − am
  = 2Mr₊ (ω − m Ω_H)` with `Ω_H = a/(2Mr₊)` — the origin of the superradiance threshold;
* for a = 0.9 M: `M Ω_H ∈ (0.3133, 0.3135)`;
* the superradiance bound for m = 2, M = 10 M_sun: `f < 0.6268/(2π · 4.9265 × 10⁻⁵ s)`,
  which lies between 2020 and 2030 Hz; and the Schwarzschild ringdown frequency for
  62 M_sun, between 194 and 196 Hz.
-/

namespace WikiPhysics.TeukolskyEquation

theorem horizons_are_roots (M a s : ℝ) (hs : s ^ 2 = M ^ 2 - a ^ 2) :
    (M + s) ^ 2 - 2 * M * (M + s) + a ^ 2 = 0 ∧ (M - s) ^ 2 - 2 * M * (M - s) + a ^ 2 = 0 := by
  constructor <;> linear_combination hs

theorem horizon_identity (M a r : ℝ) (hΔ : r ^ 2 - 2 * M * r + a ^ 2 = 0) :
    r ^ 2 + a ^ 2 = 2 * M * r := by linarith

theorem K_at_horizon (M a r ω m : ℝ) (hM : M ≠ 0) (hr : r ≠ 0)
    (hΔ : r ^ 2 - 2 * M * r + a ^ 2 = 0) :
    (r ^ 2 + a ^ 2) * ω - a * m = 2 * M * r * (ω - m * (a / (2 * M * r))) := by
  have h : r ^ 2 + a ^ 2 = 2 * M * r := by linarith
  rw [h]
  first
  | (field_simp; ring)
  | field_simp

theorem omegaH_a09 :
    (0.3133:ℝ) < 0.9 / (2 * (1 + Real.sqrt 0.19)) ∧ 0.9 / (2 * (1 + Real.sqrt 0.19)) < (0.3135:ℝ) := by
  have h1 : (0.4358:ℝ) < Real.sqrt 0.19 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : Real.sqrt 0.19 < (0.4359:ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hpos : (0:ℝ) < 2 * (1 + Real.sqrt 0.19) := by positivity
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

theorem superradiance_frequency :
    (2020:ℝ) < 0.6268 / (2 * Real.pi * 4.9265e-5) ∧ 0.6268 / (2 * Real.pi * 4.9265e-5) < (2030:ℝ) := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hpos : (0:ℝ) < 2 * Real.pi * 4.9265e-5 := by positivity
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

theorem ringdown_frequency :
    (194:ℝ) < 0.37367 / (2 * Real.pi * (62 * 4.9265e-6)) ∧
    0.37367 / (2 * Real.pi * (62 * 4.9265e-6)) < (196:ℝ) := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hpos : (0:ℝ) < 2 * Real.pi * (62 * 4.9265e-6) := by positivity
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

end WikiPhysics.TeukolskyEquation
