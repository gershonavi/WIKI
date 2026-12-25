import WikiPhysics.Basic

/-!
# Chirped pulse amplification (הגברת פולסים מצויצים)

**No experimental axiom.** The article's numbers (bandwidth of a 30 fs pulse, the group-delay
dispersion needed to stretch it, the B-integral with and without stretching, a Treacy
compressor length, peak power and focal intensity) are design estimates with typical
inputs, not comparisons with a specific measurement.

Checks:
* `bandwidth_30fs`: transform-limited Gaussian, `Δλ = 0.441 λ²/(cΔt)` for `λ = 800 nm`,
  `Δt = 30 fs` lies in (31.3, 31.4) nm (with the exact SI value of c);
* `stretch_lower_bound`: `τ₀√(1+x²) ≥ τ₀|x|`; `stretch_parameter`: with `φ₂ = 3.25·10⁶ fs²`
  the parameter `x = 4 ln2 φ₂/τ₀²` exceeds 10⁴ (`ln 2 > 0.6931471803`);
* `b_integral`: `B = (2π/λ) n₂ I L` with `n₂ = 3.2·10⁻²⁰ m²/W`, `L = 1 cm`: unstretched
  (`I = 3.33·10¹⁷ W/m²`) `B > 800`, stretched ×10⁴ `B < 0.1`;
* `treacy_bracket`: the Treacy bracket `1−(λ/d−sinγ)²` for 1480 lines/mm, `λ = 800 nm`,
  `sin γ = 0.5` lies in (0.532, 0.533); the resulting compressor length `G ≈ 0.32 m`
  quoted in the article is computed numerically, not proved here;
* `peak_power`: `1 J/30 fs = 3.33·10¹³ W`.
-/

namespace WikiPhysics.ChirpedPulseAmplification

open WikiPhysics

theorem bandwidth_30fs :
    (31.3e-9:ℝ) < 0.441 * (800e-9) ^ 2 / (c * 30e-15) ∧ 0.441 * (800e-9:ℝ) ^ 2 / (c * 30e-15) < 31.4e-9 := by
  simp only [c]
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

theorem stretch_lower_bound (τ0 x : ℝ) (h0 : 0 ≤ τ0) : τ0 * |x| ≤ τ0 * Real.sqrt (1 + x ^ 2) := by
  apply mul_le_mul_of_nonneg_left _ h0
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith)

theorem stretch_parameter : (1e4:ℝ) < 4 * Real.log 2 * 3.25e6 / 30 ^ 2 := by
  have h := Real.log_two_gt_d9
  rw [lt_div_iff₀ (by norm_num)]
  nlinarith

theorem b_integral :
    (800:ℝ) < 2 * Real.pi / 0.8e-6 * 3.2e-20 * 3.33e17 * 0.01 ∧
      2 * Real.pi / 0.8e-6 * 3.2e-20 * 3.33e13 * 0.01 < (0.1:ℝ) := by
  have p1 := Real.pi_gt_d2
  have p2 := Real.pi_lt_d2
  have e1 : 2 * Real.pi / 0.8e-6 * 3.2e-20 * 3.33e17 * 0.01 = Real.pi * 266.4 := by ring_nf; norm_num
  have e2 : 2 * Real.pi / 0.8e-6 * 3.2e-20 * 3.33e13 * 0.01 = Real.pi * 0.02664 := by ring_nf; norm_num
  rw [e1, e2]
  constructor <;> nlinarith

/-- Treacy factor: `λ³/(πc²d²)` times `[1−(λ/d−sinγ)²]^{−3/2}`; with `q = 1−(λ/d−sinγ)²`
we check `G = φ₂·√q³ /(λ³/(πc²d²))` through bounds on `q`. -/
theorem treacy_bracket :
    (0.532:ℝ) < 1 - (0.8e-6 / (1e-3 / 1480) - 0.5) ^ 2 ∧ 1 - (0.8e-6 / (1e-3 / 1480) - (0.5:ℝ)) ^ 2 < 0.533 := by
  constructor <;> norm_num

theorem peak_power : (3.33e13:ℝ) < 1 / 30e-15 ∧ (1:ℝ) / 30e-15 < 3.34e13 := by
  constructor <;> norm_num

end WikiPhysics.ChirpedPulseAmplification
