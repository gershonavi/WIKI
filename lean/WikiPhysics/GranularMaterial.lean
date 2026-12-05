import WikiPhysics.Basic

/-!
# Granular material

Checks for the Hebrew article "חומר גרגרי":

* Janssen: the force balance on a slice gives `σ' = ρg − σ/λ` with `λ = R/(2μK)`, and
  `σ(z) = ρgλ(1 − e^{−z/λ})` solves it (a genuine derivative); the wheat-silo example
  (`λ = 7.5 m`, `p∞ ≈ 58.9 kPa` against 235 kPa hydrostatic at 30 m);
* a grain on a slope stays put iff `tan θ ≤ μ`;
* a head-on collision of equal grains with restitution `e` destroys `(1 − e²)(v₁ − v₂)²/4` of
  kinetic energy (per unit mass);
* Haff's law: `T(t) = T₀/(1 + t/τ)²` has `T' = −2T₀/(τ(1 + t/τ)³)`;
* Ulam model: `⟨z⟩ = 1/2`, `⟨z²⟩ = 1/3` (integrals), the second-moment update, the steady state
  `⟨ε²⟩ = 2⟨ε⟩²`, and the Laplace transform `g = 1/(1 + λT)` solving `λg' + g = g²`;
* the densest packing of equal spheres `π/(3√2)` is between 0.7404 and 0.7405.
-/

namespace WikiPhysics.GranularMaterial

open WikiPhysics

/-! ## Janssen effect -/

/-- Slice of a silo: weight `ρgπR²dz` minus wall friction `2πR·μKσ·dz`, per area `πR²`. -/
theorem janssen_balance (ρ g R μ K σ : ℝ) (hR : R ≠ 0) (hμ : μ ≠ 0) (hK : K ≠ 0) :
    (ρ * g * Real.pi * R ^ 2 - 2 * Real.pi * R * μ * K * σ) / (Real.pi * R ^ 2)
      = ρ * g - σ / (R / (2 * μ * K)) := by
  have hp := Real.pi_pos.ne'
  field_simp <;> ring

/-- `σ(z) = ρgλ(1 − e^{−z/λ})` solves `σ' = ρg − σ/λ`. -/
theorem janssen_solution (ρg lam z : ℝ) (hl : lam ≠ 0) :
    HasDerivAt (fun z => ρg * lam * (1 - Real.exp (-z / lam)))
      (ρg - ρg * lam * (1 - Real.exp (-z / lam)) / lam) z := by
  have h1 : HasDerivAt (fun z => -z / lam) (-1 / lam) z := ((hasDerivAt_id' z).neg).div_const lam
  have h2 := ((h1.exp).const_sub 1).const_mul (ρg * lam)
  exact h2.congr_deriv (by field_simp <;> ring)

/-- Wheat silo: `R = 3`, `μ = 0.4`, `K = 0.5` give `λ = 7.5 m`; `ρ = 800`, `g = 9.81`:
`p∞ = 58 860 Pa`, against `ρg · 30 = 235 440 Pa` for a liquid. -/
theorem silo_example : (3 : ℝ) / (2 * 0.4 * 0.5) = 7.5 ∧ (800 : ℝ) * 9.81 * 7.5 = 58860 ∧
    (800 : ℝ) * 9.81 * 30 = 235440 := by norm_num

/-! ## Friction and collisions -/

/-- On a slope, `m g sin θ ≤ μ m g cos θ` iff `tan θ ≤ μ` (for `cos θ > 0`). -/
theorem repose (mg s c μ : ℝ) (hmg : 0 < mg) (hc : 0 < c) : mg * s ≤ μ * (mg * c) ↔ s / c ≤ μ := by
  rw [div_le_iff₀ hc]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

/-- Equal masses, restitution `e`: velocities after the collision, and the energy lost. -/
theorem collision_loss (v1 v2 e : ℝ) :
    let w1 := (v1 + v2) / 2 - e * (v1 - v2) / 2
    let w2 := (v1 + v2) / 2 + e * (v1 - v2) / 2
    (v1 ^ 2 + v2 ^ 2) / 2 - (w1 ^ 2 + w2 ^ 2) / 2 = (1 - e ^ 2) * (v1 - v2) ^ 2 / 4 := by
  intro w1 w2
  simp only [w1, w2]
  ring

/-- Momentum is conserved in that collision. -/
theorem collision_momentum (v1 v2 e : ℝ) :
    ((v1 + v2) / 2 - e * (v1 - v2) / 2) + ((v1 + v2) / 2 + e * (v1 - v2) / 2) = v1 + v2 := by ring

/-- Haff's law: derivative of `T₀ ((1 + t/τ)(1 + t/τ))⁻¹`. -/
theorem haff (T0 τ t : ℝ) (hτ : τ ≠ 0) (hu : 0 < 1 + t / τ) :
    HasDerivAt (fun t => T0 * ((1 + t / τ) * (1 + t / τ))⁻¹)
      (-2 * T0 / (τ * (1 + t / τ) ^ 3)) t := by
  have h : HasDerivAt (fun t => 1 + t / τ) (1 / τ) t :=
    ((hasDerivAt_id' t).div_const τ).const_add 1
  have hne : (1 + t / τ) * (1 + t / τ) ≠ 0 := mul_ne_zero hu.ne' hu.ne'
  have h3 := ((h.mul h).inv hne).const_mul T0
  refine h3.congr_deriv ?_
  have := hu.ne'
  simp only [Pi.mul_apply]
  field_simp <;> ring

/-! ## Ulam model -/

theorem mean_z : ∫ z in (0 : ℝ)..1, z = 1 / 2 := by
  simp [integral_id]

theorem mean_z2 : ∫ z in (0 : ℝ)..1, z ^ 2 = 1 / 3 := by
  rw [integral_pow]; norm_num

/-- `⟨ε²(t+dt)⟩ − ⟨ε²(t)⟩ = dt (−Γ/3 ⟨ε²⟩ + 2Γ/3 ⟨ε⟩²)`. -/
theorem second_moment_step (m1 m2 Γ dt : ℝ) :
    (1 - Γ * dt) * m2 + Γ * dt * (1 / 3) * (2 * m2 + 2 * m1 ^ 2) - m2
      = dt * (-(Γ / 3) * m2 + 2 * Γ / 3 * m1 ^ 2) := by ring

theorem steady_state (m1 m2 Γ : ℝ) (hΓ : Γ ≠ 0) (h : -(Γ / 3) * m2 + 2 * Γ / 3 * m1 ^ 2 = 0) :
    m2 = 2 * m1 ^ 2 := by
  have : Γ * (2 * m1 ^ 2 - m2) = 0 := by linarith
  rcases mul_eq_zero.mp this with h1 | h1
  · exact absurd h1 hΓ
  · linarith

/-- `g(λ) = 1/(1 + λT)`, `g' = −T/(1 + λT)²`: `λ g' + g = g²`. -/
theorem laplace_fixed_point (l T : ℝ) (h : 1 + l * T ≠ 0) :
    l * (-T / (1 + l * T) ^ 2) + 1 / (1 + l * T) = (1 / (1 + l * T)) ^ 2 := by
  field_simp <;> ring

/-! ## Packing -/

theorem kepler : 0.7404 < Real.pi / (3 * Real.sqrt 2) ∧ Real.pi / (3 * Real.sqrt 2) < 0.7405 := by
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  have s1 : (1.41421 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have s2 : Real.sqrt 2 < 1.41422 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs : 0 < Real.sqrt 2 := by linarith
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

end WikiPhysics.GranularMaterial
