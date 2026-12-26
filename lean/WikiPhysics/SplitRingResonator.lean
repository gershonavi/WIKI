import WikiPhysics.Basic

/-!
# Split-ring resonator (מהוד טבעת מפוצלת)

* **No experimental axiom.** The resonance frequency and the effective-permeability band of a
  split-ring array depend on the exact geometry and substrate of each device; the article's
  numbers come from an illustrative circuit model with stated parameters, not from a specific
  measurement, so there is no measured value to compare with.
* **Exact algebra.**
  - `lossless_response`: the lossless ring current gives `ω/(1/(ωC) − ωL) = −(ω²/L)/(ω² − 1/(LC))`,
    the step that turns the circuit equation into the Lorentz form of `μ_eff`.
  - `filling_fraction`: with the stacked-ring (solenoid) inductance `L = μ₀ π r²/l`, the prefactor
    `μ₀ π² r⁴/(a² l L)` equals the filling fraction `F = π r²/a²`.
  - `negative_band`: if `ω₀² < ω²` and `ω²(1 − F) < ω₀²` then `1 − Fω²/(ω² − ω₀²) < 0`;
    `positive_above_band`: if `ω²(1 − F) > ω₀²` (and `ω > ω₀`) it is positive.
* **Numbers (model of the article).** Ring radius 2 mm, stacking period 1 mm, copper thickness
  35 μm, ring spacing 0.2 mm, `ε_r = 4.4`. Since `ε₀ μ₀ = 1/c²` exactly in the SI,
  `LC = π² · 3.08 × 10⁻⁶ / c²` (s²) and `f₀² = c²/(4π⁴ · 3.08 × 10⁻⁶) ∈ (7.48, 7.50) × 10¹⁹ Hz²`,
  i.e. `f₀ ≈ 8.65 GHz` (`resonance_freq_sq`); the free-space wavelength `c/8.654 GHz ∈ (34.6, 34.7) mm`;
  the band edge factor `1/√0.75 ∈ (1.15469, 1.15471)` for `F = 0.25`.
* **Not checked.** The loop-inductance and gap-capacitance estimates themselves, the
  kinetic-inductance saturation curve, Pendry's double-ring formula and the history.
-/

namespace WikiPhysics.SplitRingResonator
open WikiPhysics

noncomputable section

theorem lossless_response (w L C : ℝ) (hw : w ≠ 0) (hL : L ≠ 0) (hC : C ≠ 0)
    (hres : w ^ 2 * L * C ≠ 1) :
    w / (1 / (w * C) - w * L) = -(w ^ 2 / L) / (w ^ 2 - 1 / (L * C)) := by
  have e1 : 1 / (w * C) - w * L = (1 - w ^ 2 * L * C) / (w * C) := by
    first | (field_simp; ring) | field_simp | ring
  have e2 : w ^ 2 - 1 / (L * C) = (w ^ 2 * L * C - 1) / (L * C) := by
    first | (field_simp; ring) | field_simp | ring
  rw [e1, e2]
  have h3 : 1 - w ^ 2 * L * C ≠ 0 := sub_ne_zero.mpr (Ne.symm hres)
  have h4 : w ^ 2 * L * C - 1 ≠ 0 := sub_ne_zero.mpr hres
  first | (field_simp; ring) | field_simp | ring

theorem filling_fraction (mu0 r a l : ℝ) (hm : mu0 ≠ 0) (hr : r ≠ 0) (ha : a ≠ 0) (hl : l ≠ 0) :
    mu0 * Real.pi ^ 2 * r ^ 4 / (a ^ 2 * l * (mu0 * Real.pi * r ^ 2 / l)) = Real.pi * r ^ 2 / a ^ 2 := by
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  first | (field_simp; ring) | field_simp

theorem negative_band (F w w0 : ℝ) (h1 : w0 ^ 2 < w ^ 2) (h2 : w ^ 2 * (1 - F) < w0 ^ 2) :
    1 - F * w ^ 2 / (w ^ 2 - w0 ^ 2) < 0 := by
  have hpos : 0 < w ^ 2 - w0 ^ 2 := by linarith
  rw [sub_neg, lt_div_iff₀ hpos]
  nlinarith

theorem positive_above_band (F w w0 : ℝ) (h1 : w0 ^ 2 < w ^ 2) (h2 : w0 ^ 2 < w ^ 2 * (1 - F)) :
    0 < 1 - F * w ^ 2 / (w ^ 2 - w0 ^ 2) := by
  have hpos : 0 < w ^ 2 - w0 ^ 2 := by linarith
  rw [sub_pos, div_lt_iff₀ hpos]
  nlinarith

/-! ## Numbers of the worked example -/

/-- `ε_r t π r/(2d)` without the factor π, and `r²/l`: their product is `3.08 × 10⁻⁶` (SI). -/
theorem geometry_product : ((2e-3 : ℝ) ^ 2 / 1e-3) * (4.4 * 35e-6 * 2e-3 / (2 * 2e-4)) = 3.08e-6 := by
  norm_num

theorem resonance_freq_sq :
    7.48e19 < c ^ 2 / (4 * (Real.pi ^ 2) ^ 2 * 3.08e-6) ∧
      c ^ 2 / (4 * (Real.pi ^ 2) ^ 2 * 3.08e-6) < 7.50e19 := by
  have hp1 := Real.pi_gt_d4
  have hp2 := Real.pi_lt_d4
  have s1 : (3.1415 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith
  have s2 : Real.pi ^ 2 < (3.1416 : ℝ) ^ 2 := by nlinarith
  have q1 : ((3.1415 : ℝ) ^ 2) ^ 2 < (Real.pi ^ 2) ^ 2 := by nlinarith
  have q2 : (Real.pi ^ 2) ^ 2 < ((3.1416 : ℝ) ^ 2) ^ 2 := by nlinarith
  have hpos : 0 < 4 * (Real.pi ^ 2) ^ 2 * 3.08e-6 := by positivity
  unfold c
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

theorem free_space_wavelength : 34.6e-3 < c / 8.654e9 ∧ c / 8.654e9 < 34.7e-3 := by
  unfold c; constructor <;> norm_num

theorem band_edge : 1.15469 < 1 / Real.sqrt 0.75 ∧ 1 / Real.sqrt 0.75 < 1.15471 := by
  have hs1 : (0.866025 : ℝ) < Real.sqrt 0.75 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs2 : Real.sqrt 0.75 < (0.866026 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hpos : 0 < Real.sqrt 0.75 := by linarith
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

theorem electrically_small : 8.6 < (34.6 : ℝ) / 4 ∧ (34.6 : ℝ) / 4 < 8.7 := by
  constructor <;> norm_num

end

end WikiPhysics.SplitRingResonator
