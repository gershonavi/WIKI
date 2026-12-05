import WikiPhysics.Basic

/-!
# קבוע תנועה — conserved quantities, checked

* Harmonic oscillator: if `x' = v`, `v' = −ω² x`, then `E = v²/2 + ω² x²/2` has zero derivative.
* Explicit solution `x = A cos ωt`: `E = ω² A² / 2` at every time.
* Free particle: `C(x, v, t) = x − v t` is constant along `x = x₀ + v t` (a constant of motion that is
  not an integral of motion, because it depends on `t` explicitly).
* Poisson brackets: `{L_z, H} = 0` for any central potential, and `{L_x, L_y} = L_z`
  (Poisson's theorem: brackets of constants of motion are constants of motion).
* Quantum: `[σ_z, b σ_z] = 0`, but `σ_x σ_z − σ_z σ_x ≠ 0`; in an energy eigenstate
  `⟨[H, Q]⟩ = E⟨Q⟩ − ⟨Q⟩E = 0`.
-/

namespace WikiPhysics.ConstantOfMotion
open WikiPhysics

/-- Energy of the harmonic oscillator is conserved. -/
theorem oscillator_energy (x v : ℝ → ℝ) (ω t : ℝ) (hx : HasDerivAt x (v t) t)
    (hv : HasDerivAt v (-ω ^ 2 * x t) t) :
    HasDerivAt (fun s => v s * v s / 2 + ω ^ 2 * (x s * x s) / 2) 0 t := by
  have h := ((hv.mul hv).div_const 2).add (((hx.mul hx).const_mul (ω ^ 2)).div_const 2)
  refine h.congr_deriv ?_
  ring

/-- Along the explicit solution the energy equals `ω²A²/2`. -/
theorem oscillator_energy_value (A ω t : ℝ) :
    (-A * ω * Real.sin (ω * t)) ^ 2 / 2 + ω ^ 2 * (A * Real.cos (ω * t)) ^ 2 / 2 = ω ^ 2 * A ^ 2 / 2 := by
  have h := Real.sin_sq_add_cos_sq (ω * t)
  linear_combination (ω ^ 2 * A ^ 2 / 2) * h

/-- `C = x − v t` is constant along free motion. -/
theorem free_particle_C (x₀ v t : ℝ) : (x₀ + v * t) - v * t = x₀ := by ring

theorem free_particle_C_deriv (x₀ v t : ℝ) :
    HasDerivAt (fun s => (x₀ + v * s) - v * s) 0 t := by
  have h1 := ((hasDerivAt_id' t).const_mul v).const_add x₀
  have h2 := (hasDerivAt_id' t).const_mul v
  exact (h1.sub h2).congr_deriv (by ring)

/-- `{L_z, H}` for `H = (p_x² + p_y²)/2m + V(x² + y²)`; `dV` stands for `V'(x² + y²)`.
The bracket `Σ (∂L/∂q ∂H/∂p − ∂L/∂p ∂H/∂q)` with `∂L/∂x = p_y`, `∂L/∂y = −p_x`, `∂L/∂p_x = −y`,
`∂L/∂p_y = x`, `∂H/∂p = p/m`, `∂H/∂x = 2x dV`, `∂H/∂y = 2y dV` vanishes. -/
theorem Lz_conserved (x y px py m dV : ℝ) :
    (py * (px / m) + (-px) * (py / m)) - ((-y) * (2 * x * dV) + x * (2 * y * dV)) = 0 := by
  ring

/-- `{L_x, L_y} = L_z`, written out from the partial derivatives. -/
theorem Lx_Ly_bracket (x y z px py pz : ℝ) :
    let dLx_q : Fin 3 → ℝ := ![0, pz, -py]
    let dLx_p : Fin 3 → ℝ := ![0, -z, y]
    let dLy_q : Fin 3 → ℝ := ![-pz, 0, px]
    let dLy_p : Fin 3 → ℝ := ![z, 0, -x]
    (∑ i, (dLx_q i * dLy_p i - dLx_p i * dLy_q i)) = x * py - y * px := by
  simp [Fin.sum_univ_three]
  ring

/-- Pauli matrices (real ones) and commutators. -/
def σx : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
def σz : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]

theorem sz_commutes (b : ℝ) : (b • σz) * σz - σz * (b • σz) = 0 := by
  rw [Matrix.smul_mul, Matrix.mul_smul, sub_self]

theorem sx_sz_commutator : σx * σz - σz * σx = !![0, -2; 2, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [σx, σz, Matrix.mul_fin_two]

/-- In an eigenstate `H ψ = E ψ`, `⟨ψ|HQ − QH|ψ⟩ = E q − q E = 0` (`q = ⟨ψ|Q|ψ⟩`). -/
theorem stationary (E q : ℝ) : E * q - q * E = 0 := by ring

end WikiPhysics.ConstantOfMotion
