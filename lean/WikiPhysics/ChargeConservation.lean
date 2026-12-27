import WikiPhysics.Basic

/-!
# Charge conservation (שימור מטען)

Experimental axioms with the published bars:
* `(q_p + q_e)/e = (−0.1 ± 1.1) × 10⁻²¹` (Bressi et al. 2011, one sigma);
* electron lifetime for `e → ν γ`: at least `6.6 × 10²⁸` years (Borexino 2015, 90 % C.L.), a one-sided bound.

Theory: exact neutrality lies in the first bar; the repulsion that the bar still allows is below
2 × 10⁻⁶ of gravity; the arithmetic that leads from the event limit to the lifetime.
Also: the continuity equation from the Schrödinger equation (algebraic step), the divergence of the
Ampère–Maxwell law (algebraic step), relaxation of a charge in a conductor, bookkeeping of charges in reactions.
The divergence theorem and Noether's theorem are not formalised here.
-/

namespace WikiPhysics.ChargeConservation

open Real

noncomputable section

/-! ## Neutral atoms -/

axiom eps : ℝ
axiom eps_bar : (pm (-0.1e-21) 1.1e-21).mem eps
theorem neutrality_within_error_bar : (pm (-0.1e-21) 1.1e-21).mem 0 := by
  constructor
  · show (-0.1e-21 : ℝ) - 1.1e-21 ≤ 0
    norm_num
  · show (0 : ℝ) ≤ -0.1e-21 + 1.1e-21
    norm_num

/-- `k e²/(G m_H²)` with rounded constants -/
def forceRatio : ℝ := 8.98755e9 * (1.602177e-19) ^ 2 / (6.6743e-11 * (1.67353e-27) ^ 2)
theorem forceRatio_value : 1.234e36 < forceRatio ∧ forceRatio < 1.235e36 := by
  unfold forceRatio; constructor <;> norm_num
theorem eps_sq : eps ^ 2 ≤ (1.2e-21) ^ 2 := by
  have h1 := eps_bar.1; have h2 := eps_bar.2
  norm_num at h1 h2
  have h3 : -(1.2e-21 : ℝ) ≤ eps := by norm_num; linarith
  have h4 : eps ≤ (1.2e-21 : ℝ) := by norm_num; linarith
  exact sq_le_sq' h3 h4
theorem repulsion_small : eps ^ 2 * forceRatio < 2e-6 := by
  have h1 := eps_sq
  have h2 := forceRatio_value
  have h3 : eps ^ 2 * forceRatio ≤ (1.2e-21) ^ 2 * forceRatio :=
    mul_le_mul_of_nonneg_right h1 (by linarith [h2.1])
  have h4 : (1.2e-21 : ℝ) ^ 2 * forceRatio < (1.2e-21) ^ 2 * 1.235e36 :=
    mul_lt_mul_of_pos_left h2.2 (by norm_num)
  have h5 : (1.2e-21 : ℝ) ^ 2 * 1.235e36 < 2e-6 := by norm_num
  linarith
theorem equal_forces : 0.99 < (9e-19 : ℝ) ^ 2 * forceRatio ∧ (9e-19 : ℝ) ^ 2 * forceRatio < 1.01 := by
  unfold forceRatio; constructor <;> norm_num

/-! ## Electron lifetime -/

axiom tau_e : ℝ
/-- years, 90 % C.L. -/
axiom tau_e_bound : (6.6e28 : ℝ) ≤ tau_e
/-- the statistical limit from 379 events -/
theorem limit_arithmetic : |(9.19e31 : ℝ) * (408 / 365.25) * 0.264 / 379 - 7.15e28| < 0.01e28 := by
  rw [abs_lt]; constructor <;> norm_num
/-- a body with 2.3e28 electrons loses fewer than one in 2.8 years -/
theorem human_body : 2.3e28 / tau_e < 1 / 2.8 := by
  have h := tau_e_bound
  have hp : 0 < tau_e := lt_of_lt_of_le (by norm_num) h
  rw [div_lt_div_iff₀ hp (by norm_num)]
  have : (2.3e28 : ℝ) * 2.8 < 6.6e28 := by norm_num
  linarith
/-- two massless products share `m c²` equally: `E₁ + E₂ = m`, `E₁ = E₂` -/
theorem photon_energy (E1 E2 m : ℝ) (h : E1 + E2 = m) (hp : E1 = E2) : E1 = m / 2 := by linarith
theorem photon_keV : (510.999 : ℝ) / 2 = 255.4995 := by norm_num

/-! ## Continuity -/

/-- `ψ_t = −i(−a ψ'' + Vψ)`, i.e. Schrödinger with `ħ = 1`, `a = 1/2m`, in real and imaginary parts:
`u_t = −a v'' + V v`, `v_t = a u'' − V u`. The potential cancels in `∂t(u²+v²)`. -/
theorem schrodinger_continuity (u v uxx vxx V a : ℝ) :
    2 * u * (-a * vxx + V * v) + 2 * v * (a * uxx - V * u) = -(2 * a * (u * vxx - v * uxx)) := by ring
/-- divergence of the current `2a(u v' − v u')` -/
theorem current_divergence (u v : ℝ → ℝ) (x ux vx uxx vxx a : ℝ) (u' v' : ℝ → ℝ)
    (h1 : HasDerivAt u ux x) (h2 : HasDerivAt v vx x) (h3 : HasDerivAt u' uxx x) (h4 : HasDerivAt v' vxx x)
    (hu : u' x = ux) (hv : v' x = vx) :
    HasDerivAt (fun s => 2 * a * (u s * v' s - v s * u' s)) (2 * a * (u x * vxx - v x * uxx)) x := by
  have h := ((h1.mul h4).sub (h2.mul h3)).const_mul (2 * a)
  convert h using 1
  rw [hu, hv]; ring
/-- divergence of Ampère–Maxwell -/
theorem maxwell (mu0 e0 divJ dtDivE rhot : ℝ) (hm : mu0 ≠ 0) (he : e0 * dtDivE = rhot)
    (h : 0 = mu0 * divJ + mu0 * (e0 * dtDivE)) : rhot + divJ = 0 := by
  rw [he] at h
  have : mu0 * (rhot + divJ) = 0 := by linarith
  exact (mul_eq_zero.mp this).resolve_left hm

/-- the decay of excess charge solves `ρ' = −(σ/ε)ρ` -/
theorem relaxation (r0 k t : ℝ) :
    HasDerivAt (fun s => r0 * Real.exp (-k * s)) (-k * (r0 * Real.exp (-k * t))) t := by
  have h1 : HasDerivAt (fun s : ℝ => -k * s) (-k) t := by simpa using (hasDerivAt_id t).const_mul (-k)
  have h2 := h1.exp.const_mul r0
  convert h2 using 1
  ring
theorem pure_water : |(80 : ℝ) * 8.854e-12 / 5.5e-6 - 1.29e-4| < 0.01e-4 := by rw [abs_lt]; constructor <;> norm_num
theorem tap_water : |(80 : ℝ) * 8.854e-12 / 0.05 - 14.2e-9| < 0.1e-9 := by rw [abs_lt]; constructor <;> norm_num
theorem capacitor : |(1 : ℝ) / (8.854e-12 * 0.01) - 1.13e13| < 0.01e13 := by rw [abs_lt]; constructor <;> norm_num

/-- relativity of simultaneity: `γ v L/c²` for `v = 0.6c`, `L/c = 1 s`; `γ = 1.25` -/
theorem gamma_value : (1.25 : ℝ) ^ 2 * (1 - 0.6 ^ 2) = 1 := by norm_num
theorem time_gap : (1.25 : ℝ) * 0.6 * 1 = 0.75 := by norm_num

/-! ## Bookkeeping -/

theorem beta_quark : (-1 / 3 : ℚ) = 2 / 3 + (-1) + 0 := by norm_num
theorem generation : 3 * ((2 / 3 : ℚ) + (-1 / 3)) + (-1) + 0 = 0 := by norm_num
theorem proton_quarks : (2 / 3 : ℚ) + 2 / 3 - 1 / 3 = 1 ∧ (2 / 3 : ℚ) - 1 / 3 - 1 / 3 = 0 := by norm_num

end

end WikiPhysics.ChargeConservation
