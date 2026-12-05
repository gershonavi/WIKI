import WikiPhysics.Basic

/-!
# Hamiltonian fluid mechanics

Checks for the Hebrew article "מכניקת זורמים המילטונית":

* barotropic thermodynamics: with `p = ρe' − e`, `dp/dρ = ρe''` (so `e'' = p'/ρ`);
* isothermal gas: `e = c²ρ ln ρ` has `e' = c²(ln ρ + 1)`, `e'' = c²/ρ` and `p = c²ρ`;
* the gradient of the kinetic energy for irrotational flow: if `∂ᵢuⱼ = ∂ⱼuᵢ` then
  `Σⱼ uⱼ ∂ᵢuⱼ = Σⱼ uⱼ ∂ⱼuᵢ`, i.e. `∇(u²/2) = (u·∇)u`;
* energy conservation of any canonical system: `Σ (H_ρ H_φ − H_φ H_ρ) = 0`;
* sound waves: the linearised equations give `ω² = ρ₀e''(ρ₀)k² = p'(ρ₀)k²`;
* speed of sound in air at 20 °C, `√(γp/ρ)` with γ = 1.4, p = 101 325 Pa, ρ = 1.2041 kg/m³, lies in
  343.0–343.5 m/s, inside the measured 343.2 ± 0.5 m/s (an axiom).
-/

namespace WikiPhysics.HamiltonianFluid

open WikiPhysics

/-- `p(ρ) = ρ e'(ρ) − e(ρ)` has derivative `ρ e''(ρ)`. -/
theorem pressure_deriv (e e' e'' : ℝ → ℝ) (ρ : ℝ) (he : HasDerivAt e (e' ρ) ρ)
    (he' : HasDerivAt e' (e'' ρ) ρ) :
    HasDerivAt (fun r => r * e' r - e r) (ρ * e'' ρ) ρ := by
  have := ((hasDerivAt_id' ρ).mul he').sub he
  refine this.congr_deriv ?_
  ring

/-- Isothermal internal energy density `c²ρ ln ρ`. -/
theorem iso_e1 (c ρ : ℝ) (hρ : 0 < ρ) :
    HasDerivAt (fun r => c ^ 2 * (r * Real.log r)) (c ^ 2 * (Real.log ρ + 1)) ρ := by
  have h := (hasDerivAt_id' ρ).mul (Real.hasDerivAt_log hρ.ne')
  have := h.const_mul (c ^ 2)
  refine this.congr_deriv ?_
  field_simp <;> ring

theorem iso_e2 (c ρ : ℝ) (hρ : 0 < ρ) :
    HasDerivAt (fun r => c ^ 2 * (Real.log r + 1)) (c ^ 2 / ρ) ρ := by
  have := ((Real.hasDerivAt_log hρ.ne').add_const 1).const_mul (c ^ 2)
  refine this.congr_deriv ?_
  field_simp

theorem iso_pressure (c ρ : ℝ) : ρ * (c ^ 2 * (Real.log ρ + 1)) - c ^ 2 * (ρ * Real.log ρ) = c ^ 2 * ρ := by
  ring

/-- `∇(u²/2) = (u·∇)u` when the velocity gradient is symmetric (zero vorticity). -/
theorem grad_kinetic {n : ℕ} (u : Fin n → ℝ) (D : Fin n → Fin n → ℝ) (hD : ∀ i j, D i j = D j i)
    (i : Fin n) : ∑ j, u j * D i j = ∑ j, u j * D j i := by
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [hD]

/-- Energy conservation for canonical equations `ρ̇ = H_φ`, `φ̇ = −H_ρ`. -/
theorem energy_conserved {n : ℕ} (Hρ Hφ : Fin n → ℝ) :
    ∑ i, (Hρ i * Hφ i + Hφ i * (-Hρ i)) = 0 := by
  rw [← Finset.sum_const_zero]
  refine Finset.sum_congr rfl ?_
  intro i _
  ring

/-- Linearised sound: `ρ₁ = A cos(kx − ωt)` solves `ρ̈₁ = ρ₀e''ρ₁''` iff `ω² = ρ₀e''k²` (amplitudes). -/
theorem sound_dispersion (ρ0 e2 k ω A : ℝ) (h : ω ^ 2 = ρ0 * e2 * k ^ 2) :
    -(ω ^ 2) * A = ρ0 * e2 * (-(k ^ 2) * A) := by
  rw [h]; ring

/-- Speed of sound in air, adiabatic `p ∝ ρ^γ`: `c² = γp/ρ`. -/
theorem air_c2 : (343.0 : ℝ) ^ 2 < 1.4 * 101325 / 1.2041 ∧ 1.4 * 101325 / 1.2041 < (343.5 : ℝ) ^ 2 := by
  norm_num

theorem air_c : (343.0 : ℝ) < Real.sqrt (1.4 * 101325 / 1.2041) ∧
    Real.sqrt (1.4 * 101325 / 1.2041) < (343.5 : ℝ) := by
  obtain ⟨h1, h2⟩ := air_c2
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; exact h1
  · rw [Real.sqrt_lt' (by norm_num)]; exact h2

/-- Measured speed of sound in dry air at 20 °C (m/s). -/
axiom c_air_meas : ℝ
axiom c_air_meas_bar : (pm 343.2 0.5).mem c_air_meas

theorem air_within_error_bar : (pm 343.2 0.5).mem (Real.sqrt (1.4 * 101325 / 1.2041)) := by
  obtain ⟨h1, h2⟩ := air_c
  generalize Real.sqrt (1.4 * 101325 / 1.2041) = s at h1 h2 ⊢
  simp only [pm, Bar.mem]
  constructor <;> linarith

end WikiPhysics.HamiltonianFluid
