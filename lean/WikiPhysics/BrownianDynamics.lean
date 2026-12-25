import WikiPhysics.Basic

/-!
# Brownian dynamics (דינמיקה בראונית)

**No experimental axiom.** Brownian dynamics is a simulation method (the overdamped
limit of the Langevin equation); there is no single measured number that the method
"predicts". The file checks the exact algebra and the arithmetic of the article:
* the stationary variance of the Euler–Maruyama scheme in a harmonic trap,
  `v = (1-a)² v + 2a  ⇒  v = 2/(2-a)` (in units of `kT/k`, with `a = k Δt/γ`), which is
  larger than the exact value 1 for every step `0 < a < 2`;
* the exact Ornstein–Uhlenbeck update keeps the variance 1 for any step;
* the derivative of the Langevin mean-square displacement
  `2D(t - τ(1 - e^{-t/τ}))` is `2D(1 - e^{-t/τ})` (it tends to `2D`, the Brownian slope);
* the momentum relaxation time of a sphere, `m/γ = (4/3)πρa³/(6πηa) = 2ρa²/(9η)`, and its
  value `≈ 1.248 × 10⁻⁷ s` for a silica bead (`ρ = 2000 kg/m³`, `a = 0.5 μm`, water);
* the Stokes–Einstein coefficient of that bead at 298.15 K, `D ≈ 4.91 × 10⁻¹³ m²/s`;
* the ratio of the Oseen coupling to the self-diffusion, `(kT/8πηr)/(kT/6πηa) = 3a/(4r)`.
The viscosity `η = 0.89 mPa·s` is used as an input, not as an axiom with a bar.
-/

namespace WikiPhysics.BrownianDynamics

open WikiPhysics Real

/-- Fixed point of the Euler–Maruyama variance recursion `v ← (1-a)² v + 2a`. -/
theorem em_stationary_variance (a v : ℝ) (ha : 0 < a) (ha2 : a < 2)
    (hv : v = (1 - a) ^ 2 * v + 2 * a) : v = 2 / (2 - a) := by
  have h2 : (2 - a) ≠ 0 := by linarith
  rw [eq_div_iff h2]
  have h3 : a * (v * (2 - a) - 2) = 0 := by linear_combination hv
  rcases mul_eq_zero.mp h3 with h4 | h4
  · linarith
  · linarith

/-- The Euler–Maruyama variance exceeds the exact Boltzmann variance 1. -/
theorem em_variance_too_large (a : ℝ) (ha : 0 < a) (ha2 : a < 2) : 1 < 2 / (2 - a) := by
  rw [lt_div_iff₀ (by linarith)]; linarith

/-- Exact Ornstein–Uhlenbeck update: variance 1 is preserved for any step. -/
theorem ou_exact_variance (a : ℝ) : Real.exp (-2 * a) * 1 + (1 - Real.exp (-2 * a)) = 1 := by
  ring

/-- Derivative of the Langevin mean-square displacement. -/
theorem msd_hasDerivAt (D τ t : ℝ) (hτ : τ ≠ 0) :
    HasDerivAt (fun s : ℝ => 2 * D * (s - τ * (1 - Real.exp (-s / τ))))
      (2 * D * (1 - Real.exp (-t / τ))) t := by
  have h1 : HasDerivAt (fun s : ℝ => -s / τ) (-1 / τ) t := ((hasDerivAt_id' t).neg).div_const τ
  have h2 := h1.exp
  have h3 := ((hasDerivAt_id' t).sub (((hasDerivAt_const t (1:ℝ)).sub h2).const_mul τ)).const_mul (2 * D)
  convert h3 using 1
  field_simp
  try ring

/-- Momentum relaxation time of a sphere: the factors of π cancel. -/
theorem tau_p_formula (ρ a η : ℝ) (ha : 0 < a) (hη : 0 < η) :
    ρ * (4 / 3 * π * a ^ 3) / (6 * π * η * a) = 2 * ρ * a ^ 2 / (9 * η) := by
  have hp := Real.pi_pos
  field_simp
  ring

theorem tau_p_silica :
    (1.248e-7:ℝ) < 2 * 2000 * (0.5e-6:ℝ) ^ 2 / (9 * 0.89e-3) ∧
    2 * 2000 * (0.5e-6:ℝ) ^ 2 / (9 * 0.89e-3) < 1.249e-7 := by
  constructor <;> norm_num

/-- Stokes–Einstein diffusion coefficient of a 0.5 μm bead in water at 25 °C. -/
noncomputable def D_bead : ℝ := kB * 298.15 / (6 * π * 0.89e-3 * 0.5e-6)

theorem D_bead_value : (4.90e-13:ℝ) < D_bead ∧ D_bead < 4.92e-13 := by
  unfold D_bead kB
  have hp := Real.pi_pos
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith [Real.pi_lt_d4]
  · rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_gt_d4]

/-- Oseen coupling relative to self-diffusion: `3a/(4r)`. -/
theorem oseen_ratio (kT η a r : ℝ) (hk : 0 < kT) (hη : 0 < η) (ha : 0 < a) (hr : 0 < r) :
    (kT / (8 * π * η * r)) / (kT / (6 * π * η * a)) = 3 * a / (4 * r) := by
  have hp := Real.pi_pos
  field_simp
  ring

end WikiPhysics.BrownianDynamics
