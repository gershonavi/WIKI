import WikiPhysics.Basic

/-!
# Quantum gas (גז קוונטי)

Experimental axiom: the lambda point of liquid helium-4 at saturated vapour pressure,
`T_λ = 2.1768 K`; the bar `±0.0005 K` is **ours** (the value itself is a fixed point of
the ITS-90 temperature scale).

Theory: the ideal Bose gas condenses when `n λ_T³ = ζ(3/2) ≈ 2.612`, with
`λ_T = h/√(2π m k_B T)`. Equivalently (squaring) `n² h⁶ = ζ² (2π m k_B T)³`.
At the density of liquid helium at the lambda point (`ρ = 146.2 kg/m³`, input) the file
proves `n² h⁶ > 2.612² (2π m k_B T)³` for every `T` in the bar — the ideal-gas condensation
temperature (≈ 3.15 K) lies **above** the bar, i.e. the ideal Bose gas does not reproduce
`T_λ` (interactions matter). Also checked: the degeneracy parameter of air at room
conditions, and the classical limit of the Bose occupation `y/(1 − y) → y`.
-/

namespace WikiPhysics.QuantumGas

open WikiPhysics Real

def mHe : ℝ := 4.0026 * 1.66053906660e-27
noncomputable def nHe : ℝ := 146.2 / (4.0026 * 1.66053906660e-27)

axiom Tlam : ℝ
axiom Tlam_bar : (2.1768 - 0.0005:ℝ) ≤ Tlam ∧ Tlam ≤ 2.1768 + 0.0005

theorem helium_degenerate_at_lambda (T : ℝ) (hb : (2.1768 - 0.0005:ℝ) ≤ T ∧ T ≤ 2.1768 + 0.0005) :
    (2.612:ℝ) ^ 2 * (2 * π * mHe * kB * T) ^ 3 < nHe ^ 2 * h ^ 6 := by
  have hT : T ≤ 2.1773 := by linarith [hb.2]
  have hT0 : 0 ≤ T := by linarith [hb.1]
  have hp := Real.pi_lt_d4
  have hp0 := Real.pi_pos
  have h1 : π * T ≤ 3.1416 * 2.1773 := mul_le_mul hp.le hT hT0 (by norm_num)
  have c : (0:ℝ) < 2 * mHe * kB := by unfold mHe kB; norm_num
  have h2 : 2 * mHe * kB * (π * T) ≤ 2 * mHe * kB * (3.1416 * 2.1773) :=
    mul_le_mul_of_nonneg_left h1 c.le
  have e1 : 2 * π * mHe * kB * T = 2 * mHe * kB * (π * T) := by ring
  have hpos : 0 ≤ 2 * π * mHe * kB * T := by rw [e1]; positivity
  have h3 : (2 * π * mHe * kB * T) ^ 3 ≤ (2 * mHe * kB * (3.1416 * 2.1773)) ^ 3 := by
    rw [e1] at hpos ⊢; exact pow_le_pow_left₀ hpos h2 3
  have h4 : (2.612:ℝ) ^ 2 * (2 * mHe * kB * (3.1416 * 2.1773)) ^ 3 < nHe ^ 2 * h ^ 6 := by
    unfold mHe nHe kB h; norm_num
  nlinarith [h3, h4]

theorem ideal_bec_outside_error_bar :
    (2.612:ℝ) ^ 2 * (2 * π * mHe * kB * Tlam) ^ 3 < nHe ^ 2 * h ^ 6 :=
  helium_degenerate_at_lambda Tlam Tlam_bar

/-- Air at 300 K: `n λ³` with `n = 2.5 × 10²⁵ m⁻³`, `λ = 1.875 × 10⁻¹¹ m` (inputs) is tiny. -/
theorem air_classical : (2.5e25:ℝ) * (1.875e-11) ^ 3 < 1e-6 := by norm_num

/-- Bose occupation with fugacity factor `y = e^{-(ε-μ)/kT}`: `1/(1/y − 1) = y/(1 − y)`,
which tends to the Boltzmann value `y` when `y → 0`. -/
theorem bose_occupation (y : ℝ) (hy0 : y ≠ 0) : 1 / (1 / y - 1) = y / (1 - y) := by
  rw [div_sub_one hy0, one_div_div]

end WikiPhysics.QuantumGas
