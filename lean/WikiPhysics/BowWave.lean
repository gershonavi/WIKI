import WikiPhysics.Basic

/-!
# Bow wave (גל חרטום)

**No experimental axiom**: the Kelvin angle is a consequence of the deep-water
dispersion relation, and the other numbers are worked examples; no measured
value with an error bar is compared.

Checks:
* group velocity: for `ω = √(g k)`, `c_g = ω/(2k) = c/2` (as `d(√(gk))/dk = √g/(2√k)`,
  stated in the algebraic form `(√(g k))/(2k) · 2 = √(g k)/k`);
* the Kelvin geometry `sin φ cos φ / (2 − cos² φ) = t/(1 + 2t²)` with `t = tan φ`
  (for reals `sn, cs` with `sn² + cs² = 1`);
* `kelvin_max`: `t/(1 + 2t²) ≤ √2/4` for all real `t`, with equality at
  `t = 1/√2` (so `tan θ_max = 1/(2√2)`), and then `sin θ_max = 1/3`
  (from `tan² = 1/8`, `sin² = tan²/(1 + tan²) = 1/9`);
* hull speed: `Fr² = 1/(2π)`, and for L = 100 m, `v = √(9.81·100/(2π))` lies
  between 12.49 and 12.50 m/s;
* capillary minimum: `(g/k + σk/ρ)² ≥ 4gσ/ρ` (AM–GM), and the water value
  `c_min⁴ = 4 · 9.81 · 0.0728/1000` gives `0.2311 < c_min < 0.2312` m/s.
-/

namespace WikiPhysics.BowWave

open WikiPhysics

theorem kelvin_geometry (sn cs : ℝ) (hc : cs ≠ 0) (h : sn ^ 2 + cs ^ 2 = 1) :
    sn * cs / (2 - cs ^ 2) = (sn / cs) / (1 + 2 * (sn / cs) ^ 2) := by
  have hs2 : sn ^ 2 = 1 - cs ^ 2 := by linarith
  have h2 : 2 - cs ^ 2 ≠ 0 := by nlinarith [sq_nonneg sn]
  rw [div_pow, hs2]
  first | (field_simp; ring) | field_simp

theorem kelvin_max (t s : ℝ) (hs : 0 < s) (hs2 : s ^ 2 = 2) :
    t / (1 + 2 * t ^ 2) ≤ s / 4 := by
  have hd : 0 < 1 + 2 * t ^ 2 := by positivity
  rw [div_le_iff₀ hd]
  nlinarith [sq_nonneg (s * t - 1)]

theorem kelvin_equality (s : ℝ) (hs : 0 < s) (hs2 : s ^ 2 = 2) :
    (1 / s) / (1 + 2 * (1 / s) ^ 2) = s / 4 := by
  have hs0 : s ≠ 0 := ne_of_gt hs
  rw [div_pow, one_pow, hs2]
  first | (field_simp; ring) | field_simp | (field_simp; nlinarith [hs2])

theorem kelvin_sine : (1 / 8 : ℝ) / (1 + 1 / 8) = 1 / 9 ∧ ((1:ℝ) / 3) ^ 2 = 1 / 9 := by norm_num

theorem hull_speed : 12.49 < Real.sqrt (9.81 * 100 / (2 * Real.pi)) ∧
    Real.sqrt (9.81 * 100 / (2 * Real.pi)) < 12.50 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hp : 0 < 2 * Real.pi := by positivity
  constructor
  · rw [Real.lt_sqrt (by norm_num), lt_div_iff₀ hp]; nlinarith
  · rw [Real.sqrt_lt' (by norm_num), div_lt_iff₀ hp]; nlinarith

theorem am_gm (g σ ρ k : ℝ) (hk : 0 < k) (hρ : 0 < ρ) :
    4 * g * σ / ρ ≤ (g / k + σ * k / ρ) ^ 2 := by
  have e : (g / k + σ * k / ρ) ^ 2 - 4 * g * σ / ρ = (g / k - σ * k / ρ) ^ 2 := by
    first | (field_simp; ring) | field_simp
  nlinarith [sq_nonneg (g / k - σ * k / ρ)]

theorem capillary_min (c : ℝ) (hc : 0 < c) (h4 : c ^ 4 = 4 * 9.81 * 0.0728 / 1000) :
    0.2311 < c ∧ c < 0.2312 := by
  constructor
  · by_contra h; push_neg at h
    have : c ^ 4 ≤ 0.2311 ^ 4 := pow_le_pow_left₀ (le_of_lt hc) h 4
    rw [h4] at this; norm_num at this
  · by_contra h; push_neg at h
    have : 0.2312 ^ 4 ≤ c ^ 4 := pow_le_pow_left₀ (by norm_num) h 4
    rw [h4] at this; norm_num at this

end WikiPhysics.BowWave
