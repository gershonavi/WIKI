import WikiPhysics.Basic

/-!
# Fokker–Planck equation (משוואת פוקר–פלאנק)

Checks of the worked examples of the article. No experimental axiom: the examples are model
calculations (Stokes–Einstein, optical trap) with rounded inputs (ours): `T = 293 K`,
water viscosity `10⁻³ Pa s`, bead radius `0.5 μm`, trap stiffness `10⁻⁶ N/m`.

* **Ornstein–Uhlenbeck stationary state**: for drift `μ(x) = −θx` and constant `D`, the
  Gaussian `p(x) = exp(−θx²/(2D))` has `p'(x) = −(θx/D) p(x)` (checked with `HasDerivAt`), so
  the probability current `J = μp − D p'` vanishes identically.
* **Boltzmann form**: with `μ = −U'/γ`, `D = k_BT/γ`, the zero-current condition
  `μp = Dp'` is solved by `p' = −(U'/k_BT) p` (symbolic identity `μ/D = −U'/k_BT`).
* **Stokes–Einstein**: `D = k_BT/(6πηa)` between `4.29 × 10⁻¹³` and `4.30 × 10⁻¹³ m²/s`.
* **Optical trap**: relaxation rate `k/γ` between 106.0 and 106.2 s⁻¹, positional variance
  `k_BT/k = 4.0453 × 10⁻¹⁵ m²`, corner frequency `k/(2πγ)` between 16.8 and 16.9 Hz.
-/

namespace WikiPhysics.FokkerPlanck

open WikiPhysics Real

theorem ou_gaussian_deriv (θ D x : ℝ) (hD : D ≠ 0) :
    HasDerivAt (fun x => Real.exp (-(θ * x ^ 2) / (2 * D)))
      (-(θ * x / D) * Real.exp (-(θ * x ^ 2) / (2 * D))) x := by
  have h := (((hasDerivAt_pow 2 x).const_mul θ).neg.div_const (2 * D)).exp
  convert h using 1
  first
    | (field_simp; ring)
    | (simp; field_simp; ring)
    | (norm_num; field_simp; ring)
    | (push_cast; field_simp; ring)

theorem ou_zero_current (θ D x p : ℝ) (hD : D ≠ 0) :
    (-θ * x) * p - D * (-(θ * x / D) * p) = 0 := by
  first | (field_simp; ring) | field_simp

theorem boltzmann_ratio (U' γ kT : ℝ) (hγ : γ ≠ 0) (hk : kT ≠ 0) :
    (-U' / γ) / (kT / γ) = -U' / kT := by
  first | (field_simp; ring) | field_simp | (rw [div_div_div_cancel_right₀ hγ])

/-- Thermal energy at 293 K. -/
noncomputable def kT : ℝ := kB * 293

/-- Stokes drag of a 0.5 μm-radius bead in water, written as `π · 3 × 10⁻⁹`. -/
noncomputable def gam : ℝ := 6 * π * 1e-3 * 0.5e-6

theorem stokes_einstein : 4.29e-13 < kT / gam ∧ kT / gam < 4.30e-13 := by
  have p1 := pi_gt_d4; have p2 := pi_lt_d4
  have hp : 0 < π := pi_pos
  unfold kT gam kB
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

theorem trap_rate : 106.0 < 1e-6 / gam ∧ 1e-6 / gam < 106.2 := by
  have p1 := pi_gt_d4; have p2 := pi_lt_d4
  unfold gam
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

theorem trap_variance : kT / 1e-6 = 4.0453015700000e-15 := by
  unfold kT kB; norm_num

theorem corner_frequency : 16.8 < 1e-6 / (2 * π * gam) ∧ 1e-6 / (2 * π * gam) < 16.9 := by
  have p1 := pi_gt_d4; have p2 := pi_lt_d4
  have hsq1 : (3.1415 : ℝ) ^ 2 < π ^ 2 := by nlinarith
  have hsq2 : π ^ 2 < (3.1416 : ℝ) ^ 2 := by nlinarith
  have hk : 2 * π * gam = π ^ 2 * 6e-9 := by unfold gam; ring
  rw [hk]
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

end WikiPhysics.FokkerPlanck
