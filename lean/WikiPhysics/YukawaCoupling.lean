import WikiPhysics.Basic

/-!
# Yukawa coupling (צימוד יוקאווה)

* The radial function `u(r) = C e^{−μ r}` satisfies `u'' = μ² u` (two `HasDerivAt` statements).
* Range of pion exchange, ratios of the potential, the minimal coupling for a bound state
  (the critical number 1.68 is a quoted numerical result), `f²` of the pion.
* Expansion around the Higgs vacuum: `(y/√2)(v + h) = m + (m/v) h` with `m = y v/√2`.
* The coupling of the tau, the `h → ττ` width, the one-loop running of the top coupling.
* Trace algebra: `4(p₁·p₂ − m²) = 2 m_H² β²`.

**Experimental axioms**: the ATLAS 2026 coupling modifiers (arXiv:2608.07332, Table 5, resolved
fit with κ_c = κ_t), with the **published** 68 % bars: κ_t = 0.93 (+0.06 −0.05),
κ_b = 0.91 (+0.10 −0.09), κ_τ = 0.94 ± 0.06, κ_μ = 1.08 (+0.25 −0.31).
`sm_within_error_bar` shows that the Standard Model value 1 lies inside the bars of b, τ, μ;
`top_sm_outside_one_sigma` and `top_sm_within_two_sigma` say honestly that for the top quark it lies
outside the 68 % bar and inside a doubled bar (doubling is ours).
Not checked: the delta-function normalisation, the Feynman amplitude, the tensor force.
-/

namespace WikiPhysics.YukawaCoupling

open Real

noncomputable section

def u (C μ r : ℝ) : ℝ := C * Real.exp (-μ * r)

theorem u_deriv (C μ r : ℝ) : HasDerivAt (u C μ) (u (-μ * C) μ r) r := by
  have h1 : HasDerivAt (fun x : ℝ => -μ * x) (-μ) r := by
    simpa using (hasDerivAt_id r).const_mul (-μ)
  have h2 := (h1.exp).const_mul C
  unfold u
  convert h2 using 1
  ring

/-- hence `u'' = μ² u` -/
theorem u_second (C μ r : ℝ) :
    HasDerivAt (fun x => u (-μ * C) μ x) (μ ^ 2 * u C μ r) r := by
  have h := u_deriv (-μ * C) μ r
  convert h using 1
  unfold u; ring

/-! ## Pion exchange -/

theorem pion_range : |(197.3 : ℝ) / 138 - 1.43| < 0.001 := by
  rw [abs_lt]; constructor <;> norm_num
theorem bound_coupling : |(1.68 : ℝ) * 138 / 939 - 0.247| < 0.001 := by
  rw [abs_lt]; constructor <;> norm_num
theorem f_squared : |(13.6 : ℝ) * (138 / 1878) ^ 2 - 0.0734| < 0.0001 := by
  rw [abs_lt]; constructor <;> norm_num

/-- tensor operator for spins along and across the axis: `S = 3 a − 1` with `σ₁·σ₂ = 1` -/
theorem tensor_values : (3 : ℝ) * 1 - 1 = 2 ∧ (3 : ℝ) * 0 - 1 = -1 := by constructor <;> norm_num

/-! ## Mass from the Yukawa term; `s` stands for √2 -/

theorem mass_and_coupling (y v h s m : ℝ) (hv : v ≠ 0) (hm : m = y * v / s) (hs : s ≠ 0) :
    y / s * (v + h) = m + m / v * h := by
  rw [hm]; field_simp

theorem y_tau : 0.01020 < 1.4142 * (1.777 : ℝ) / 246.22 ∧ 1.4142 * (1.777 : ℝ) / 246.22 < 0.01021 := by
  constructor <;> norm_num
theorem y_top : |1.4142 * (172.6 : ℝ) / 246.22 - 0.991| < 0.001 := by
  rw [abs_lt]; constructor <;> norm_num
theorem y_e : |1.4142 * (0.511e-3 : ℝ) / 246.22 - 2.94e-6| < 0.01e-6 := by
  rw [abs_lt]; constructor <;> norm_num

theorem trace_kinematics (mH m p : ℝ) (hH : mH ≠ 0) (h1 : mH ^ 2 = 2 * m ^ 2 + 2 * p) :
    4 * (p - m ^ 2) = 2 * mH ^ 2 * (1 - 4 * m ^ 2 / mH ^ 2) := by
  have hp : p = mH ^ 2 / 2 - m ^ 2 := by linarith
  rw [hp]; field_simp; ring

/-- `h → ττ` width in GeV, neglecting `β³` -/
theorem tau_width : 2.58e-4 < 0.01021 ^ 2 * 125.2 / (16 * π) ∧
    0.01021 ^ 2 * 125.2 / (16 * π) < 2.61e-4 := by
  have h1 := Real.pi_gt_d4; have h2 := Real.pi_lt_d4
  have hp : (0 : ℝ) < 16 * π := by linarith
  norm_num at h1 h2
  constructor
  · rw [lt_div_iff₀ hp]; norm_num; linarith
  · rw [div_lt_iff₀ hp]; norm_num; linarith

theorem tau_branching : |(0.26 : ℝ) / 4.1 - 0.063| < 0.001 := by
  rw [abs_lt]; constructor <;> norm_num
theorem mu_tau_ratio : |((1777 : ℝ) / 105.66) ^ 2 - 283| < 1 := by
  rw [abs_lt]; constructor <;> norm_num

theorem running_top : |(9 / 2 * (0.93 : ℝ) ^ 2 - 8 * 1.17 ^ 2 - 9 / 4 * 0.65 ^ 2 - 17 / 12 * 0.36 ^ 2)
    - (-8.19)| < 0.01 := by rw [abs_lt]; constructor <;> norm_num

/-! ## Measured coupling modifiers -/

axiom κ_t : ℝ
axiom κ_t_bar : 0.88 ≤ κ_t ∧ κ_t ≤ 0.99
axiom κ_b : ℝ
axiom κ_b_bar : 0.82 ≤ κ_b ∧ κ_b ≤ 1.01
axiom κ_τ : ℝ
axiom κ_τ_bar : 0.88 ≤ κ_τ ∧ κ_τ ≤ 1.00
axiom κ_μ : ℝ
axiom κ_μ_bar : 0.77 ≤ κ_μ ∧ κ_μ ≤ 1.33

/-- the Standard Model prediction for every fermion -/
def κSM : ℝ := 1

theorem sm_within_error_bar : (0.82 ≤ κSM ∧ κSM ≤ 1.01) ∧ (0.88 ≤ κSM ∧ κSM ≤ 1.00) ∧
    (0.77 ≤ κSM ∧ κSM ≤ 1.33) := by unfold κSM; norm_num

theorem top_sm_outside_one_sigma : κ_t < κSM := by
  have := κ_t_bar.2; unfold κSM; norm_num at this ⊢; linarith

theorem top_sm_within_two_sigma : 0.93 - 2 * 0.05 ≤ κSM ∧ κSM ≤ 0.93 + 2 * 0.06 := by
  unfold κSM; norm_num

/-- the ratio of measured τ and t couplings follows the mass ratio within 14 % -/
theorem tau_top_proportional : 0.86 < κ_τ / κ_t ∧ κ_τ / κ_t < 1.14 := by
  obtain ⟨a, b⟩ := κ_t_bar
  obtain ⟨c', d⟩ := κ_τ_bar
  have h : 0 < κ_t := by norm_num at a; linarith
  constructor
  · rw [lt_div_iff₀ h]; norm_num at *; linarith
  · rw [div_lt_iff₀ h]; norm_num at *; linarith

end

end WikiPhysics.YukawaCoupling
