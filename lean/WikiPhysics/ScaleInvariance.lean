import WikiPhysics.Basic

/-!
# Scale invariance — worked algebra and numbers

* homogeneous functions and Euler's relation for monomials;
* power spectra: white, pink (1/f) and Brownian (1/f²) noise obey P(f) = λ^Δ P(λf)
  with Δ = 0, +1, +2;
* the Pareto tail is scale-free: P(X > λx | X > x) = λ^(−α);
* scaling of the compressible (isothermal) Navier–Stokes equations;
* the primordial spectral index: exact scale invariance (n_s = 1) vs slow-roll inflation.
-/

namespace WikiPhysics.ScaleInvariance

/-- Monomials are homogeneous: (λx)ⁿ = λⁿ xⁿ. -/
theorem monomial_homogeneous (l x : ℝ) (n : ℕ) : (l * x) ^ n = l ^ n * x ^ n := mul_pow l x n

/-- Euler's relation for xⁿ: x · d/dx xⁿ = n xⁿ. -/
theorem euler_monomial (x : ℝ) (n : ℕ) : x * ((n + 1 : ℕ) * x ^ n) = (n + 1 : ℕ) * x ^ (n + 1) := by
  ring

/-- Pink noise P(f) = 1/f: P(f) = λ¹ P(λf). -/
theorem pink (l f : ℝ) (hl : l ≠ 0) (hf : f ≠ 0) : 1 / f = l * (1 / (l * f)) := by
  field_simp

/-- Brownian noise P(f) = 1/f²: P(f) = λ² P(λf). -/
theorem brown (l f : ℝ) (hl : l ≠ 0) (hf : f ≠ 0) : 1 / f ^ 2 = l ^ 2 * (1 / (l * f) ^ 2) := by
  field_simp

/-- With the convention P(f) = λ^Δ P(λf), pink noise does NOT have Δ = −1:
for λ = 2, f = 1 we would need 1 = 2⁻¹ · 2⁻¹·… i.e. 1 = 1/4. -/
theorem pink_not_minus_one : (1 : ℝ) / 1 ≠ (1 / 2) * (1 / (2 * 1)) := by norm_num

/-- Pareto tail S(x) = (x/x_m)^(−α): S(λx)/S(x) = λ^(−α), independent of x. -/
theorem pareto_scale (l x xm α : ℝ) (hl : 0 < l) (hx : 0 < x) (hm : 0 < xm) :
    (l * x / xm) ^ (-α) / (x / xm) ^ (-α) = l ^ (-α) := by
  have ht : 0 < (x / xm) ^ (-α) := Real.rpow_pos_of_pos (div_pos hx hm) _
  rw [mul_div_assoc, Real.mul_rpow hl.le (div_pos hx hm).le, mul_div_assoc, div_self ht.ne', mul_one]

/-- Compressible isothermal Navier–Stokes, P = c_s²ρ. Try u'(x,t) = a·u(λx, τt),
ρ'(x,t) = b·ρ(λx, τt). The terms scale as: ρ∂ₜu → abτ, ρu·∇u → a²bλ, ∇P → bλ,
μ∇²u → aλ², and continuity needs τ = aλ. The choice a = 1, τ = λ, b = λ matches all four. -/
theorem compressible_scaling (l : ℝ) :
    let a := (1 : ℝ); let b := l; let τ := l
    a * b * τ = a ^ 2 * b * l ∧ a * b * τ = b * l ∧ a * b * τ = a * l ^ 2 ∧ τ = a * l := by
  simp only; refine ⟨by ring, by ring, by ring, by ring⟩

/-- The scaling u' = λu(λx, λ²t), ρ' = λρ(λx, λ²t) (a = λ, τ = λ², b = λ) does not balance the
pressure term against the inertial term: abτ = λ⁴ but bλ = λ². For λ = 2: 16 ≠ 4. -/
theorem parabolic_scaling_fails : ¬ (∀ l : ℝ, 0 < l → l * l * l ^ 2 = l * l) := by
  intro h; have := h 2 (by norm_num); norm_num at this

/-- Incompressible Navier–Stokes (ρ fixed, b = 1): a = λ, τ = λ², pressure P' = λ²P.
Inertia abτ = λ³, advection a²bλ = λ³, viscosity aλ² = λ³, pressure λ²·λ = λ³. -/
theorem incompressible_scaling (l : ℝ) :
    l * 1 * l ^ 2 = l ^ 2 * 1 * l ∧ l * 1 * l ^ 2 = l * l ^ 2 ∧ l * 1 * l ^ 2 = l ^ 2 * l := by
  refine ⟨by ring, by ring, by ring⟩

/-- Reynolds similarity: a 1:4 model car in the same air needs 4× the speed:
(30 · 4)/1.5e-5 = (120 · 1)/1.5e-5 = 8 × 10⁶. -/
theorem reynolds_model : (30 : ℝ) * 4 / 1.5e-5 = 120 * 1 / 1.5e-5 ∧ (30 : ℝ) * 4 / 1.5e-5 = 8e6 := by
  constructor <;> norm_num

/-- Mass breaks scale invariance: the electron's reduced Compton length ħ/(m_e c)
∈ (3.861, 3.862) × 10⁻¹³ m. -/
theorem electron_compton :
    (3.861e-13 : ℝ) < 1.054571817e-34 / (9.1093837e-31 * 299792458) ∧
    (1.054571817e-34 : ℝ) / (9.1093837e-31 * 299792458) < 3.862e-13 := by
  constructor <;> norm_num

/-- Ising anomalous dimension from the ε-expansion at ε = 1: ε²/54 ∈ (0.0185, 0.0186). -/
theorem eta_eps : (0.0185 : ℝ) < 1 / 54 ∧ (1 : ℝ) / 54 < 0.0186 := by constructor <;> norm_num

/-- Slow-roll (Starobinsky-type) inflation: n_s = 1 − 2/N with N = 57 e-folds. -/
noncomputable def nsSlowRoll (N : ℝ) : ℝ := 1 - 2 / N

/-- Planck 2018: n_s = 0.9649 ± 0.0042. -/
axiom ns : ℝ
axiom ns_measured : (pm 0.9649 0.0042).mem ns

theorem slow_roll_within_error_bar : (pm 0.9649 0.0042).mem (nsSlowRoll 57) := by
  unfold nsSlowRoll; constructor <;> norm_num

/-- An exactly scale-invariant (Harrison–Zel'dovich) spectrum, n_s = 1, is excluded. -/
theorem harrison_zeldovich_excluded : ¬ (pm 0.9649 0.0042).mem 1 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

end WikiPhysics.ScaleInvariance
