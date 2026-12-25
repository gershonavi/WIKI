import WikiPhysics.Basic

/-!
# Brownian dynamics (דינמיקה בראונית)

**No experimental axiom.** Brownian dynamics is a simulation method; the article's numbers
(relaxation times of a silica sphere in water, the step-size error of the Euler–Maruyama
scheme) are evaluations of formulas, not comparisons with a published measurement.

Exact checks:
* fluctuation–dissipation: the Boltzmann density has zero probability flux in the
  overdamped Fokker–Planck equation iff `D γ = k_B T` (Einstein relation);
* the Langevin mean-square displacement `2D(t − τ(1 − e^{−t/τ}))` lies between
  `2D(t − τ)` and `2Dt` (approach to the Brownian-dynamics limit);
* Euler–Maruyama in a harmonic trap (`a = kΔt/γ`) is stable iff `0 < a < 2`, and its
  stationary variance is `(k_BT/k)/(1 − a/2)`, strictly larger than the exact `k_BT/k`;
* the exact Ornstein–Uhlenbeck update keeps the variance `k_BT/k` for every step;
* the momentum relaxation time of a sphere `m/γ = 2a²ρ/(9η)` (π cancels) for
  `a = 0.5 µm`, `ρ = 2000 kg/m³`, `η = 0.89 mPa s`: between 1.248e-7 and 1.249e-7 s;
* its Stokes–Einstein diffusion coefficient at 298.15 K: between 4.89e-13 and 4.92e-13 m²/s;
* the Cholesky factor of the two-sphere Oseen mobility `[[1, c], [c, 1]]`.
-/

namespace WikiPhysics.BrownianDynamics

open WikiPhysics Real

/-- Zero flux of the Boltzmann density `J = −D p' + (F/γ) p` with `p' = −(U'/kT) p`, `F = −U'`. -/
theorem zero_flux_iff (D γ kT U' p : ℝ) (hγ : 0 < γ) (hkT : 0 < kT) (hU : U' ≠ 0) (hp : p ≠ 0) :
    (-D * (-(U' / kT) * p) + (-U' / γ) * p = 0) ↔ D * γ = kT := by
  have e : -D * (-(U' / kT) * p) + (-U' / γ) * p = U' * p * (D * γ - kT) / (kT * γ) := by
    field_simp; ring
  rw [e, div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · rcases mul_eq_zero.mp h with h1 | h1
      · rcases mul_eq_zero.mp h1 with h2 | h2
        · exact absurd h2 hU
        · exact absurd h2 hp
      · linarith
    · exfalso; have : 0 < kT * γ := by positivity
      linarith
  · intro h; left; rw [h]; ring

/-- Langevin MSD is below the Brownian-dynamics line `2Dt`. -/
theorem msd_le (D τ t : ℝ) (hD : 0 ≤ D) (hτ : 0 < τ) (ht : 0 ≤ t) :
    2 * D * (t - τ * (1 - Real.exp (-t / τ))) ≤ 2 * D * t := by
  have h1 : Real.exp (-t / τ) ≤ 1 := by
    rw [Real.exp_le_one_iff]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) hτ.le
  have h2 : 0 ≤ τ * (1 - Real.exp (-t / τ)) := mul_nonneg hτ.le (by linarith)
  nlinarith

/-- ... and above `2D(t − τ)`: the offset is at most `2Dτ`. -/
theorem msd_ge (D τ t : ℝ) (hD : 0 ≤ D) (hτ : 0 < τ) :
    2 * D * (t - τ) ≤ 2 * D * (t - τ * (1 - Real.exp (-t / τ))) := by
  have h1 : 0 < Real.exp (-t / τ) := Real.exp_pos _
  have : τ * (1 - Real.exp (-t / τ)) ≤ τ := by nlinarith
  nlinarith

/-- Stability of Euler–Maruyama for the harmonic trap. -/
theorem euler_stable_iff (a : ℝ) : |1 - a| < 1 ↔ 0 < a ∧ a < 2 := by
  rw [abs_lt]; constructor
  · rintro ⟨h1, h2⟩; constructor <;> linarith
  · rintro ⟨h1, h2⟩; constructor <;> linarith

/-- Stationary variance of Euler–Maruyama: fixed point of `v ↦ (1−a)² v + 2 (kT/γ) Δt`. -/
theorem euler_variance (kT k γ dt : ℝ) (hk : 0 < k) (hγ : 0 < γ) (hdt : 0 < dt)
    (ha : k * dt / γ < 2) :
    let a := k * dt / γ
    let v := (kT / k) / (1 - a / 2)
    v = (1 - a) ^ 2 * v + 2 * (kT / γ) * dt := by
  intro a v
  have h2 : 1 - a / 2 ≠ 0 := by
    have : a < 2 := ha
    intro h; linarith
  have hv : v * (1 - a / 2) = kT / k := by
    simp only [v]; field_simp
  have hav : a * k = k * k * dt / γ := by simp only [a]; ring
  have key : v * (1 - (1 - a) ^ 2) = 2 * (kT / γ) * dt := by
    have : v * (1 - (1 - a) ^ 2) = 2 * a * (v * (1 - a / 2)) := by ring
    rw [this, hv]; simp only [a]; field_simp
  linarith

/-- The Euler–Maruyama variance exceeds the exact Boltzmann value `kT/k`. -/
theorem euler_overestimates (kT k a : ℝ) (hkT : 0 < kT) (hk : 0 < k) (h0 : 0 < a) (h2 : a < 2) :
    kT / k < (kT / k) / (1 - a / 2) := by
  have hpos : 0 < kT / k := div_pos hkT hk
  have hd : 0 < 1 - a / 2 := by linarith
  rw [lt_div_iff₀ hd]; nlinarith

/-- The exact Ornstein–Uhlenbeck update preserves `kT/k`. -/
theorem exact_ou (kT k a : ℝ) :
    kT / k = Real.exp (-a) ^ 2 * (kT / k) + kT / k * (1 - Real.exp (-a) ^ 2) := by ring

/-- Momentum relaxation time `m/γ = (4/3 π a³ ρ)/(6π η a) = 2a²ρ/(9η)`. -/
theorem tau_p_formula (r ρ η : ℝ) (hr : 0 < r) (hη : 0 < η) :
    (4 / 3 * π * r ^ 3 * ρ) / (6 * π * η * r) = 2 * r ^ 2 * ρ / (9 * η) := by
  have hpi : π ≠ 0 := Real.pi_pos.ne'
  field_simp; ring

theorem tau_p_silica :
    (1.248e-7:ℝ) < 2 * (0.5e-6:ℝ) ^ 2 * 2000 / (9 * 0.89e-3) ∧
      2 * (0.5e-6:ℝ) ^ 2 * 2000 / (9 * 0.89e-3) < 1.249e-7 := by
  constructor <;> norm_num

/-- Stokes–Einstein `D = k_B T /(6π η a)` for `a = 0.5 µm` in water at 298.15 K. -/
theorem stokes_einstein_silica :
    (4.89e-13:ℝ) < kB * 298.15 / (6 * π * 0.89e-3 * 0.5e-6) ∧
      kB * 298.15 / (6 * π * 0.89e-3 * 0.5e-6) < 4.92e-13 := by
  have h1 := Real.pi_gt_d2
  have h2 := Real.pi_lt_d2
  have hpos : (0:ℝ) < 6 * π * 0.89e-3 * 0.5e-6 := by positivity
  unfold kB
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

/-- Oseen coupling of two spheres along their line of centres, `c = 3a/(2r)`, for `a = 0.5, r = 2`. -/
theorem oseen_coupling : (6 * 0.5 / (4 * 2) : ℝ) = 0.375 := by norm_num

/-- Cholesky factor `L = [[1,0],[c,√(1−c²)]]` reproduces `[[1,c],[c,1]]`. -/
theorem cholesky (c : ℝ) (hc : c ^ 2 ≤ 1) :
    c * c + Real.sqrt (1 - c ^ 2) * Real.sqrt (1 - c ^ 2) = 1 := by
  rw [Real.mul_self_sqrt (by linarith)]; ring

end WikiPhysics.BrownianDynamics
