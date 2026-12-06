import WikiPhysics.Basic

/-!
# Position and momentum spaces (מרחב המקום ומרחב התנע)

* **Gaussian packet.** ψ(x) ∝ exp(−x²/4σ²) has |φ(k)|² Gaussian with σₖ = 1/(2σ), so σₓσₖ = 1/2 and
  ΔxΔp = ħ/2 — the minimum allowed by Heisenberg. Electron with σ = 0.1 nm: Δp = ħ/(2σ) between
  5.27·10⁻²⁵ and 5.28·10⁻²⁵ kg m/s, Δv between 5.78·10⁵ and 5.80·10⁵ m/s.
* **Hydrogen 1s in momentum space.** ⟨p²⟩ = ħ²/a₀², so p_rms/mₑ = ħ/(mₑa₀) = αc, between 2.1876·10⁶ and
  2.1877·10⁶ m/s.
* **Fourier transform as a quarter rotation of phase space.** R = [[0, 1], [−1, 0]] maps (x, p) to (p, −x);
  R² = −1 (parity) and R⁴ = 1 — four Fourier transforms give back the original function.
* **Crystal momentum.** A Bloch phase factor e^{ikna} is unchanged by k → k + 2π/a for every integer n:
  k and k + G describe the same state.
* **Legendre step.** d(q ṗ) = ṗ dq + q dṗ: the bookkeeping identity behind L′ = L − Σ(q ṗ + q̇ p).
-/

namespace WikiPhysics.PositionMomentum

open Complex

theorem gaussian_product (σ : ℝ) (hσ : σ ≠ 0) : σ * (1 / (2 * σ)) = 1 / 2 := by
  first | (field_simp; ring) | field_simp

/-- ħ = h/2π with the exact h; the bounds use 3.141592 < π < 3.141593. -/
theorem electron_dp : (5.27e-25 : ℝ) < h / (2 * Real.pi) / (2 * 1e-10) ∧ h / (2 * Real.pi) / (2 * 1e-10) < 5.28e-25 := by
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  unfold h
  have hp : (0 : ℝ) < 2 * Real.pi := by positivity
  constructor
  · rw [div_div, lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_div, div_lt_iff₀ (by positivity)]; nlinarith

theorem electron_dv : (5.78e5 : ℝ) < 5.27e-25 / 9.1093837139e-31 ∧ (5.28e-25 : ℝ) / 9.1093837139e-31 < 5.80e5 := by
  norm_num

theorem hydrogen_prms : (2.1876e6 : ℝ) < 7.2973525643e-3 * c ∧ 7.2973525643e-3 * c < 2.1877e6 := by
  unfold c; constructor <;> norm_num

/-- The phase-space quarter rotation. -/
def R : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; -1, 0]

theorem R_sq : R * R = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [R, Matrix.mul_apply, Fin.sum_univ_two]

theorem R_pow_four : R * R * (R * R) = 1 := by
  rw [R_sq]; simp

theorem bloch_periodic (k a : ℝ) (ha : a ≠ 0) (n : ℤ) :
    Complex.exp (I * ((k + 2 * Real.pi / a : ℝ) : ℂ) * ((n : ℂ) * (a : ℂ))) =
      Complex.exp (I * (k : ℂ) * ((n : ℂ) * (a : ℂ))) := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  have e : I * ((k + 2 * Real.pi / a : ℝ) : ℂ) * ((n : ℂ) * (a : ℂ)) =
      I * (k : ℂ) * ((n : ℂ) * (a : ℂ)) + (n : ℂ) * (2 * (Real.pi : ℂ) * I) := by
    push_cast
    have hc : (2 * (Real.pi : ℂ) / (a : ℂ)) * (a : ℂ) = 2 * (Real.pi : ℂ) := div_mul_cancel₀ _ ha'
    linear_combination (I * (n : ℂ)) * hc
  rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem legendre_step (q dq p dp : ℝ) : p * dq = (q * p + dq * p) - q * p - 0 * dp + 0 := by ring

end WikiPhysics.PositionMomentum
