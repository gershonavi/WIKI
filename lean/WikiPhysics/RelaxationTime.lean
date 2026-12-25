import Mathlib

/-!
# Relaxation time

No experimental axiom: the file checks the mathematics of exponential relaxation
and the worked numbers of the article (RC circuit, Maxwell charge relaxation,
Drude collision time, chemical relaxation `1/τ = k + k'`).
Constants: `e` (exact SI), `ε0`, `m_e` (CODATA 2018) as plain defs; material
data (σ of copper, n of copper, seawater) are illustrative textbook values.
-/

namespace WikiPhysics.RelaxationTime

open Real

/-- Exponential relaxation toward equilibrium `xe`. -/
noncomputable def relax (xe x0 τ t : ℝ) : ℝ := xe + (x0 - xe) * Real.exp (-t / τ)

theorem relax_ode (xe x0 τ t : ℝ) (hτ : τ ≠ 0) :
    HasDerivAt (relax xe x0 τ) (-(relax xe x0 τ t - xe) / τ) t := by
  have h1 : HasDerivAt (fun t => -t / τ) (-1 / τ) t := by
    simpa using ((hasDerivAt_id t).neg).div_const τ
  have h2 := ((h1.exp).const_mul (x0 - xe)).const_add xe
  unfold relax
  convert h2 using 1
  field_simp
  try ring

/-- After one relaxation time the deviation has dropped by the factor `e`. -/
theorem relax_at_tau (xe x0 τ : ℝ) (hτ : τ ≠ 0) :
    relax xe x0 τ τ - xe = (x0 - xe) / Real.exp 1 := by
  unfold relax
  rw [show -τ / τ = -1 by field_simp, Real.exp_neg]
  ring

/-- Half-life `τ ln 2`: the deviation is halved. -/
theorem relax_half (xe x0 τ : ℝ) (hτ : τ ≠ 0) :
    relax xe x0 τ (τ * Real.log 2) - xe = (x0 - xe) / 2 := by
  unfold relax
  rw [show -(τ * Real.log 2) / τ = -Real.log 2 by field_simp, Real.exp_neg,
    Real.exp_log (by norm_num)]
  ring

/-- After 5τ less than 0.7 % of the deviation remains: `e^{-5} < 0.0068`. -/
theorem five_tau : Real.exp (-5) < 0.0068 := by
  have h := Real.exp_one_gt_d9
  have h5 : Real.exp 5 = Real.exp 1 ^ 5 := by
    rw [← Real.exp_nat_mul]; norm_num
  have hpos : (0:ℝ) < Real.exp 1 := Real.exp_pos 1
  have hbig : (148:ℝ) < Real.exp 5 := by
    rw [h5]
    have : (2.7182818283:ℝ) ^ 5 < Real.exp 1 ^ 5 := by
      apply pow_lt_pow_left₀ h (by norm_num) (by norm_num)
    nlinarith
  rw [Real.exp_neg]
  rw [inv_lt_comm₀ (Real.exp_pos 5) (by norm_num)]
  linarith

/-- RC circuit: R = 10 kΩ, C = 100 μF ⇒ τ = 1 s. -/
theorem rc_example : (1e4 : ℝ) * 100e-6 = 1 := by norm_num

def eps0 : ℝ := 8.8541878128e-12
def qe : ℝ := 1.602176634e-19
def me : ℝ := 9.1093837015e-31

/-- Maxwell charge relaxation `τ = ε/σ`: copper (σ = 5.96e7 S/m) and seawater
(ε_r = 80, σ = 5 S/m). -/
theorem maxwell_copper : (1.48e-19:ℝ) < eps0 / 5.96e7 ∧ eps0 / 5.96e7 < 1.49e-19 := by
  unfold eps0; constructor <;> norm_num

theorem maxwell_seawater : (1.41e-10:ℝ) < 80 * eps0 / 5 ∧ 80 * eps0 / 5 < 1.42e-10 := by
  unfold eps0; constructor <;> norm_num

/-- Drude collision time `τ = σ m / (n e²)` for copper (n = 8.49e28 m⁻³). -/
theorem drude_copper :
    (2.4e-14:ℝ) < 5.96e7 * me / (8.49e28 * qe ^ 2) ∧
    5.96e7 * me / (8.49e28 * qe ^ 2) < 2.6e-14 := by
  unfold me qe; constructor <;> norm_num

/-- Chemical relaxation `A ⇌ B`: `A(t) = Aeq + (A0 - Aeq) e^{-(k+k')t}` with
`Aeq = k' T / (k + k')` solves `dA/dt = -k A + k' (T - A)`, so `1/τ = k + k'`. -/
theorem chemical_relaxation (k k' T A0 t : ℝ) (hk : 0 < k + k') :
    HasDerivAt (relax (k' * T / (k + k')) A0 (1 / (k + k')))
      (-k * relax (k' * T / (k + k')) A0 (1 / (k + k')) t
        + k' * (T - relax (k' * T / (k + k')) A0 (1 / (k + k')) t)) t := by
  have hτ : (1 / (k + k')) ≠ 0 := by positivity
  have h := relax_ode (k' * T / (k + k')) A0 (1 / (k + k')) t hτ
  convert h using 1
  unfold relax
  field_simp
  ring

/-- Lumped thermal relaxation of a copper sphere, `τ = ρ c r / (3 h)`:
ρ = 8960, c = 385, r = 5 mm, h = 10 W/(m² K) ⇒ τ ≈ 575 s. -/
theorem copper_sphere : (574:ℝ) < 8960 * 385 * 0.005 / (3 * 10) ∧
    8960 * 385 * 0.005 / (3 * 10) < 576 := by
  have h : (8960:ℝ) * 385 * 0.005 / (3 * 10) = 17248 / 30 := by norm_num
  rw [h]
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

end WikiPhysics.RelaxationTime
