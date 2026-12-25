import Mathlib

/-!
# Newton's law of viscosity `τ = μ du/dy`

No experimental axiom: the file checks the consequences of the law used in the
article (Couette force, Poiseuille profile, force balance and flow rate, the
worked numbers) and the density independence of the kinetic-theory viscosity.
-/

namespace WikiPhysics.NewtonViscosityLaw

open Real intervalIntegral

/-- Couette flow: force `F = μ U A / h`; water (μ = 1.002 mPa·s), U = 1 m/s,
A = 0.1 m², h = 1 mm gives 0.1002 N. -/
theorem couette_example : (1.002e-3 : ℝ) * 1 * 0.1 / 1e-3 = 0.1002 := by norm_num

/-- Poiseuille velocity profile in a pipe of radius R. -/
noncomputable def u (dp μ L R r : ℝ) : ℝ := dp * (R ^ 2 - r ^ 2) / (4 * μ * L)

/-- Its radial derivative. -/
theorem u_hasDerivAt (dp μ L R r : ℝ) :
    HasDerivAt (u dp μ L R) (-(dp * r) / (2 * μ * L)) r := by
  unfold u
  have h : HasDerivAt (fun r : ℝ => R ^ 2 - r ^ 2) (0 - 2 * r) r := by
    have := ((hasDerivAt_id r).pow 2)
    simpa using (hasDerivAt_const r (R ^ 2)).sub this
  have h2 := (h.const_mul dp).div_const (4 * μ * L)
  convert h2 using 1
  · funext r; simp [mul_comm]
  · by_cases hμL : μ * L = 0
    · have : 2 * μ * L = 0 := by linarith [hμL]
      have h4 : 4 * μ * L = 0 := by linarith [hμL]
      simp [this, h4, mul_assoc] at *
      left; linarith [hμL]
    · field_simp
      ring

/-- Force balance: viscous stress `μ du/dr` equals `-Δp r / (2L)`. -/
theorem force_balance (dp μ L r : ℝ) (hμ : μ ≠ 0) (hL : L ≠ 0) :
    μ * (-(dp * r) / (2 * μ * L)) = -(dp * r) / (2 * L) := by
  field_simp

/-- Hagen–Poiseuille: `∫₀ᴿ 2π r u(r) dr = π R⁴ Δp / (8 μ L)`. -/
theorem poiseuille_flow (dp μ L R : ℝ) (hμ : μ ≠ 0) (hL : L ≠ 0) :
    ∫ r in (0:ℝ)..R, 2 * π * r * u dp μ L R r = π * R ^ 4 * dp / (8 * μ * L) := by
  have hF : ∀ x ∈ Set.uIcc (0:ℝ) R,
      HasDerivAt (fun r => 2 * π * dp / (4 * μ * L) * (R ^ 2 * r ^ 2 / 2 - r ^ 4 / 4))
        (2 * π * x * u dp μ L R x) x := by
    intro x _
    have h1 : HasDerivAt (fun r : ℝ => R ^ 2 * r ^ 2 / 2 - r ^ 4 / 4)
        (R ^ 2 * (2 * x) / 2 - 4 * x ^ 3 / 4) x := by
      have a := ((hasDerivAt_id x).pow 2).const_mul (R ^ 2)
      have b := (hasDerivAt_id x).pow 4
      have := (a.div_const 2).sub (b.div_const 4)
      convert this using 1 <;> simp
    have h2 := h1.const_mul (2 * π * dp / (4 * μ * L))
    convert h2 using 1
    unfold u
    field_simp
    ring
  rw [integral_eq_sub_of_hasDerivAt hF
    ((by unfold u; fun_prop : Continuous fun r => 2 * π * r * u dp μ L R r).intervalIntegrable _ _)]
  field_simp
  ring

/-- Worked example: water, R = 0.5 mm, L = 0.1 m, Δp = 1000 Pa:
Q ∈ (2.44, 2.46) × 10⁻⁷ m³/s. -/
theorem poiseuille_example :
    (2.44e-7 : ℝ) < π * (5e-4) ^ 4 * 1000 / (8 * 1.002e-3 * 0.1) ∧
    π * (5e-4) ^ 4 * 1000 / (8 * 1.002e-3 * 0.1) < 2.46e-7 := by
  have h1 := Real.pi_gt_d2
  have h2 := Real.pi_lt_d2
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith

/-- Kinetic theory: `μ = (1/3) n m v λ` with mean free path `λ = 1/(√2 n σ)` does
not depend on the number density `n` (Maxwell, 1860). -/
theorem viscosity_density_independent (m v σ n₁ n₂ : ℝ) (h₁ : 0 < n₁) (h₂ : 0 < n₂)
    (hσ : 0 < σ) :
    (1/3) * n₁ * m * v * (1 / (Real.sqrt 2 * n₁ * σ)) =
    (1/3) * n₂ * m * v * (1 / (Real.sqrt 2 * n₂ * σ)) := by
  have hs : 0 < Real.sqrt 2 := by positivity
  field_simp

end WikiPhysics.NewtonViscosityLaw
