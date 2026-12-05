import WikiPhysics.Basic

/-!
# פיזור קולון — Rutherford's formulas, checked

* Head-on distance of closest approach `r_min = 2 k q_a q_g/(m v²)`: for an alpha particle at
  `2·10⁷ m/s` on gold, about 27 fm.
* Hyperbola geometry: with `c = cot(Φ/2)`, `b c − b²/(b c) = 2b·(c² − 1)/(2c) = 2b cot Φ`.
* `b = r_min/2` gives `θ = 2 arctan 1 = π/2`.
* Cross-section: with `b = (r_min/2) cot(θ/2)` and `|db/dθ| = (r_min/4)/sin²(θ/2)`,
  `(b/sin θ)|db/dθ| = (r_min/4)²/sin⁴(θ/2)`.
* Reduced masses: alpha on gold ≈ 3.92 u, on aluminium ≈ 3.48 u.
* Force-based example: `k q_a q_g/(m v² b)` for `v = 1.53·10⁷ m/s`, `b = 7 fm` is ≈ 3.33.
* Thomson's random walk: `exp(−(90/0.8)²) = 10^(−12656.25/ln 10) ≈ 10^(−5496)`.
-/

namespace WikiPhysics.CoulombScattering
open WikiPhysics

/-- Closest approach in a head-on collision (SI units): between 27 and 28 fm. -/
theorem rmin_gold :
    (2.7e-14 : ℝ) < 2 * 8.988e9 * (2 * 1.602e-19) * (79 * 1.602e-19) / (6.644e-27 * (2e7) ^ 2) ∧
    2 * 8.988e9 * (2 * 1.602e-19) * (79 * 1.602e-19) / (6.644e-27 * (2e7) ^ 2) < (2.8e-14 : ℝ) := by
  constructor <;> norm_num

/-- The geometric step of Rutherford's derivation (cotangent double-angle formula in algebraic form). -/
theorem hyperbola_step (b c : ℝ) (hb : b ≠ 0) (hc : c ≠ 0) :
    b * c - b ^ 2 / (b * c) = 2 * b * ((c ^ 2 - 1) / (2 * c)) := by
  field_simp <;> ring

/-- `b = r_min/2` scatters through exactly 90°. -/
theorem ninety_degrees : 2 * Real.arctan 1 = Real.pi / 2 := by
  rw [Real.arctan_one]; ring

/-- Rutherford cross-section from `b(θ)`, with `s = sin(θ/2)`, `c = cos(θ/2)`, `sin θ = 2sc`. -/
theorem rutherford_cross_section (r s c : ℝ) (hs : s ≠ 0) (hc : c ≠ 0) :
    ((r / 2) * (c / s)) / (2 * s * c) * ((r / 4) / s ^ 2) = (r / 4) ^ 2 / s ^ 4 := by
  field_simp <;> ring

/-- Reduced masses (in u). -/
theorem mu_gold : (3.91 : ℝ) < 4 * 197 / (4 + 197) ∧ 4 * 197 / (4 + 197) < (3.93 : ℝ) := by
  constructor <;> norm_num

theorem mu_aluminium : (3.48 : ℝ) < 4 * 27 / (4 + 27) ∧ 4 * 27 / (4 + 27) < (3.49 : ℝ) := by
  constructor <;> norm_num

/-- 13 % difference: `(4 − 4·27/31)/4 = 4/31 ≈ 0.129`. -/
theorem aluminium_difference : (4 - 4 * 27 / (4 + 27 : ℝ)) / 4 = 4 / 31 := by norm_num

/-- Force-based example: `k q_a q_g/(m v² b)` for `b` = 7 fm. -/
theorem grazing_nucleus_ratio :
    (3.3 : ℝ) < 8.987e9 * 3.20e-19 * 1.26e-17 / (6.64e-27 * (1.53e7) ^ 2 * 7e-15) ∧
    8.987e9 * 3.20e-19 * 1.26e-17 / (6.64e-27 * (1.53e7) ^ 2 * 7e-15) < (3.4 : ℝ) := by
  constructor <;> norm_num

/-- Thomson's random walk: `(90/0.8)² = 12656.25`, and with `ln 10 ∈ (2.3025, 2.3026)` the
probability `e^{−12656.25}` is `10^{−x}` with `5496 < x < 5497`. -/
theorem thomson_exponent : ((90 : ℝ) / 0.8) ^ 2 = 12656.25 := by norm_num

theorem thomson_decimal (L : ℝ) (h1 : 2.3025 < L) (h2 : L < 2.3026) :
    5496 < 12656.25 / L ∧ 12656.25 / L < 5497 := by
  have hL : 0 < L := by linarith
  constructor
  · rw [lt_div_iff₀ hL]; nlinarith
  · rw [div_lt_iff₀ hL]; nlinarith

end WikiPhysics.CoulombScattering
