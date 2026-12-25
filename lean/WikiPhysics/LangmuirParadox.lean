import Mathlib

/-!
# Langmuir's paradox — time scales in a low-pressure discharge

No experimental axiom: order-of-magnitude estimates (n_e = 10^11 cm⁻³, T_e = 2 eV,
argon) and the floating-potential algebra.
-/

namespace WikiPhysics.LangmuirParadox

open Real

/-- Floating potential (in units of kT/e): with `φ = ½ ln x`, the Boltzmann factor
satisfies `(e^{-φ})² = 1/x`, i.e. `e^{-φ} = √(2π m_e / m_i)` for `x = m_i/(2π m_e)`. -/
theorem floating_boltzmann (x : ℝ) (hx : 0 < x) :
    Real.exp (-(1/2 * Real.log x)) ^ 2 = 1 / x := by
  rw [← Real.exp_nat_mul]
  rw [show ((2:ℕ):ℝ) * -(1/2 * Real.log x) = -Real.log x by push_cast; ring]
  rw [Real.exp_neg, Real.exp_log hx]
  ring

/-- Argon: `m_i/(2π m_e) = 39.948 · 1836.15 / (2π) ∈ (11660, 11690)`. -/
theorem argon_ratio : (11660:ℝ) < 39.948 * 1836.15 / (2 * π) ∧
    39.948 * 1836.15 / (2 * π) < 11690 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have hp : 0 < 2 * π := by positivity
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

/-- Electron–electron collision frequency `2.91e-6 · n · lnΛ · T^{-3/2}` (NRL, cgs) with
n = 10^11, lnΛ = 10, T = 2 eV: `2.91e6 / (2√2) ∈ (1.02, 1.03) × 10^6 s⁻¹`. -/
theorem nu_ee : (1.02e6:ℝ) < 2.91e6 / (2 * Real.sqrt 2) ∧ 2.91e6 / (2 * Real.sqrt 2) < 1.03e6 := by
  have h1 : (1.4142:ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : Real.sqrt 2 < 1.4143 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hp : 0 < 2 * Real.sqrt 2 := by positivity
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

/-- Wall transit time `L / v` for L = 2 cm, v = 5.93e5 m/s is below 34 ns,
i.e. about 30 times shorter than the collision time (~1 μs). -/
theorem transit : (2 / 100 : ℝ) / 593000 < 34e-9 := by norm_num

end WikiPhysics.LangmuirParadox
