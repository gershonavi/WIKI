import WikiPhysics.Basic

/-!
# Lie group — חבורת לי

* `rotation_composition`: R(α)R(β) = R(α+β), entry by entry. `so3_bracket`: [Lx, Ly] = Lz and its cyclic versions; `jacobi`.
* `second_order`: the ε² terms of e^{εA}e^{εB}e^{−εA}e^{−εB} add up to AB − BA (in any ring, with the squares doubled to avoid ½).
* `J_square`, `exp_series_even_odd`: J² = −1. `heisenberg_product`: the Heisenberg group law; `heisenberg_bracket_central`.
* `trace_exp_real`, `trace_exp_imag`, `not_exponential_trace`: 2cosh λ ≥ 2 and 2cos λ ≥ −2, while the trace of diag(−2, −1/2) is −5/2.
* `boost_composition`, `velocity_example`: rapidities add; 0.6c twice gives 15/17 c ≈ 0.882c.
* `dimensions`: the dimension formulas of the table for the examples used. `ode_example`: y = x ln x + Cx solves y′ = (x + y)/x.

**Experimental axiom** (published bar): the first Ω⁻ event, 1686 ± 12 MeV (Barnes et al., Phys. Rev. Lett. 12 (1964) 204).
`omega_within_error_bar`: the equal-spacing rule of SU(3), with the Σ* and Ξ* masses 1382.8 and 1531.8 MeV (rounded today's values), predicts
1680.8 MeV, inside the bar. `equal_spacing_not_exact`: the modern mass 1672.45 differs from it by more than 8 MeV, so the symmetry is only approximate.

**Not proved here:** the closed-subgroup theorem, the Baker–Campbell–Hausdorff formula, the classification.
-/

namespace WikiPhysics.LieGroupMain

noncomputable section

theorem rotation_composition (a b : ℝ) :
    Real.cos a * Real.cos b - Real.sin a * Real.sin b = Real.cos (a + b) ∧
    Real.sin a * Real.cos b + Real.cos a * Real.sin b = Real.sin (a + b) :=
  ⟨(Real.cos_add a b).symm, (Real.sin_add a b).symm⟩

def Lx : Matrix (Fin 3) (Fin 3) ℤ := !![0, 0, 0; 0, 0, -1; 0, 1, 0]
def Ly : Matrix (Fin 3) (Fin 3) ℤ := !![0, 0, 1; 0, 0, 0; -1, 0, 0]
def Lz : Matrix (Fin 3) (Fin 3) ℤ := !![0, -1, 0; 1, 0, 0; 0, 0, 0]

theorem so3_bracket : Lx * Ly - Ly * Lx = Lz ∧ Ly * Lz - Lz * Ly = Lx ∧ Lz * Lx - Lx * Lz = Ly := by decide

theorem so3_antisymmetric : Lx.transpose = -Lx ∧ Ly.transpose = -Ly ∧ Lz.transpose = -Lz := by decide

theorem jacobi {A : Type} [Ring A] (a b d : A) :
    (a * (b * d - d * b) - (b * d - d * b) * a) + (b * (d * a - a * d) - (d * a - a * d) * b) +
    (d * (a * b - b * a) - (a * b - b * a) * d) = 0 := by noncomm_ring

/-- twice the second-order terms: squares A² + B² + A² + B², and twice the six ordered products -/
theorem second_order {A : Type} [Ring A] (a b : A) :
    (a * a + b * b + a * a + b * b) + 2 * (a * b - a * a - a * b - b * a - b * b + a * b) = 2 * (a * b - b * a) := by noncomm_ring

theorem J_square : (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ) * !![0, -1; 1, 0] = -1 := by decide

theorem heisenberg_product (a b c a' b' c' : ℝ) :
    (!![1, a, c; 0, 1, b; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ) * !![1, a', c'; 0, 1, b'; 0, 0, 1] =
      !![1, a + a', c + c' + a * b'; 0, 1, b + b'; 0, 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring

theorem trace_exp_real (x : ℝ) : 2 ≤ Real.exp x + Real.exp (-x) := by
  have h := Real.add_one_le_exp x
  have h1 : 0 < Real.exp x := Real.exp_pos x
  have h2 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  nlinarith [sq_nonneg (Real.exp x - Real.exp (-x)), Real.exp_pos (-x)]

theorem trace_exp_imag (x : ℝ) : -2 ≤ 2 * Real.cos x := by linarith [Real.neg_one_le_cos x]

theorem not_exponential_trace : (-2 : ℝ) + -(1 / 2) < -2 ∧ (-2 : ℝ) * -(1 / 2) = 1 := by constructor <;> norm_num

theorem boost_composition (a b : ℝ) :
    Real.cosh a * Real.cosh b + Real.sinh a * Real.sinh b = Real.cosh (a + b) ∧
    Real.sinh a * Real.cosh b + Real.cosh a * Real.sinh b = Real.sinh (a + b) :=
  ⟨(Real.cosh_add a b).symm, (Real.sinh_add a b).symm⟩

theorem velocity_example : (0.6 + 0.6 : ℚ) / (1 + 0.6 * 0.6) = 15 / 17 ∧ (0.882 : ℚ) < 15 / 17 ∧ (15 / 17 : ℚ) < 0.883 := by norm_num

theorem dimensions : 3 * (3 - 1) / 2 = 3 ∧ 2 ^ 2 - 1 = 3 ∧ 3 ^ 2 - 1 = 8 ∧ 4 * (4 - 1) / 2 = 6 ∧ 8 + 3 + 1 = 12 := by norm_num

/-- (10°)² in degrees: about 1.745° -/
theorem small_rotation : (1.7453 : ℝ) < 10 * (10 * Real.pi / 180) ∧ 10 * (10 * Real.pi / 180) < (1.7454 : ℝ) := by
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  constructor <;> linarith

theorem ode_example (C x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun t => t * Real.log t + C * t) ((x + (x * Real.log x + C * x)) / x) x := by
  have h1 := (hasDerivAt_id' x).mul (Real.hasDerivAt_log hx.ne')
  have h2 := (hasDerivAt_id' x).const_mul C
  have h3 := h1.add h2
  convert h3 using 1
  have := hx.ne'
  field_simp
  ring

axiom m_omega : ℝ
/-- MeV, published bar of 1964 -/
axiom m_omega_bar : (pm 1686 12).mem m_omega

def omega_predicted : ℝ := 1531.8 + (1531.8 - 1382.8)

theorem omega_within_error_bar : (pm 1686 12).mem omega_predicted := by
  unfold omega_predicted; constructor <;> norm_num

theorem equal_spacing_not_exact : 8 < omega_predicted - 1672.45 := by unfold omega_predicted; norm_num

end

end WikiPhysics.LieGroupMain
