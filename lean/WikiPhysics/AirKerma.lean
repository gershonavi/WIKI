import Mathlib

/-!
# Air kerma

No experimental axiom: the file checks the arithmetic of the article's worked
examples (photon fluence and air-kerma rate of a Co-60 point source from tabulated
mass energy-absorption coefficients, the röntgen-to-air-kerma conversion, the
inverse-square law, collision vs total kerma, and narrow-beam attenuation in lead).
The interaction coefficients are tabulated values used as inputs, not derived.
-/

namespace WikiPhysics.AirKerma

open Real

/-- Photon fluence rate at 1 m (in cm⁻² s⁻¹) from 1 GBq emitting one photon per decay. -/
theorem fluence_1GBq : (7957:ℝ) < 1e9 / (4 * π * 1e4) ∧ 1e9 / (4 * π * 1e4) < 7958 := by
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

/-- Co-60, 1 GBq, 1 m: collision air-kerma rate (mGy/h) with total photon energy
2.505 MeV per decay and (μ_en/ρ)_air = 0.0267 cm²/g lies in (0.306, 0.308). -/
theorem co60_rate :
    (0.306:ℝ) < 2.505e9 * 1.602176634e-13 * 0.0267 * 1000 * 3600 * 1e3 / (4 * π * 1e4) ∧
    2.505e9 * 1.602176634e-13 * 0.0267 * 1000 * 3600 * 1e3 / (4 * π * 1e4) < 0.308 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

/-- 1 R of exposure corresponds to 2.58e-4 C/kg × 33.97 J/C = 8.76426 mGy of
collision air kerma. -/
theorem roentgen_to_kerma : (2.58e-4 : ℝ) * 33.97 = 8.76426e-3 := by norm_num

/-- Total kerma from collision kerma and radiative fraction g: `K = K_col / (1 - g)`;
splitting it back gives `K_col + K_rad`. -/
theorem kerma_split (Kcol g : ℝ) (hg : g < 1) :
    Kcol / (1 - g) = Kcol + g * (Kcol / (1 - g)) := by
  have : (1 - g) ≠ 0 := by linarith
  field_simp
  ring

/-- Inverse-square law: doubling the distance quarters the air-kerma rate. -/
theorem inverse_square (Γ A r : ℝ) (hr : r ≠ 0) :
    Γ * A / (2 * r) ^ 2 = (Γ * A / r ^ 2) / 4 := by
  field_simp
  ring

/-- Narrow-beam transmission of Co-60 photons through 5 cm of lead,
`exp(-0.0588 · 11.35 · 5)`, is below 4 %. -/
theorem lead_transmission : Real.exp (-(0.0588 * 11.35 * 5)) < 0.04 := by
  have he := Real.exp_one_gt_d9
  have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  have hpos := Real.exp_pos 1
  have hbig3 : (20:ℝ) < Real.exp 3 := by
    rw [h3]
    have : (2.7182818283:ℝ) ^ 3 < Real.exp 1 ^ 3 :=
      pow_lt_pow_left₀ he (by norm_num) (by norm_num)
    nlinarith
  have hsmall : (1.3369:ℝ) ≤ Real.exp 0.3369 := by
    have := Real.add_one_le_exp (0.3369:ℝ); linarith
  have hsplit : Real.exp (0.0588 * 11.35 * 5) = Real.exp 3 * Real.exp 0.3369 := by
    rw [← Real.exp_add]; norm_num
  have hbig : (25:ℝ) < Real.exp (0.0588 * 11.35 * 5) := by
    rw [hsplit]; nlinarith
  rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
  linarith

end WikiPhysics.AirKerma
