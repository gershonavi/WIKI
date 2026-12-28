import WikiPhysics.Basic

/-!
# SU(2)

**Experimental axiom** (degrees): period of the neutron interference under spin rotation, `704 ± 38` (Rauch et al., 1975, as
quoted in the review arXiv:1407.2526; published error).
* `su2_within_error_bar`: `720` lies inside; `so3_excluded`: `360` lies outside.

Checked: `form_closed`, `det_form` (matrices `(a, −b̄; b, ā)` are closed under products and have determinant `|a|²+|b|²`),
`sphere` (that is `x₀²+x₁²+x₂²+x₃²`), `full_turn` and `two_turns` (half-angle formula at 360° and 720°), `pauli_commutator`,
`two_rotations` (the product of two 90° rotations), `ladder_bottom` (the lowest state is `−j`), dimensions of products.

Not checked: that every element has this form, the exponential series, the covering map, the classification of
representations, the isospin ratio as a measured value.
* `pseudo_real`: `σ_y Ū σ_y = U`; `hadamard_square`.
* `character_product`: `(2cos(θ/2))² = 1 + (1 + 2cos θ)`; `ladder_spin_one`; `character_norm`: the class integral of `|χ_{1/2}|²` is 1.
* `hopf_unit`: the three spin averages form a unit vector.
-/

namespace WikiPhysics.SU2Group

open WikiPhysics Matrix

noncomputable section

axiom period : ℝ
axiom period_measured : (pm 704 38).mem period

theorem su2_within_error_bar : (pm 704 38).mem 720 := by
  constructor
  · show (704 : ℝ) - 38 ≤ 720
    norm_num
  · show (720 : ℝ) ≤ 704 + 38
    norm_num

theorem so3_excluded : (360 : ℝ) < period := by
  have h : (704 : ℝ) - 38 ≤ period := period_measured.1
  linarith

def U (a b : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![a, -(starRingEnd ℂ) b; b, (starRingEnd ℂ) a]

theorem form_closed (a b c d : ℂ) :
    U a b * U c d = U (a * c - (starRingEnd ℂ) b * d) (b * c + (starRingEnd ℂ) a * d) := by
  unfold U
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem det_form (a b : ℂ) : (U a b).det = a * (starRingEnd ℂ) a + b * (starRingEnd ℂ) b := by
  unfold U
  rw [Matrix.det_fin_two_of]
  ring

theorem sphere (x0 x1 x2 x3 : ℝ) :
    Complex.normSq ⟨x0, x3⟩ + Complex.normSq ⟨x2, x1⟩ = x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2 := by
  simp only [Complex.normSq_mk]
  ring

/-- `cos(θ/2)` and `sin(θ/2)` after one and two full turns -/
theorem full_turn : Real.cos (2 * Real.pi / 2) = -1 ∧ Real.sin (2 * Real.pi / 2) = 0 := by
  rw [show 2 * Real.pi / 2 = Real.pi by ring]
  exact ⟨Real.cos_pi, Real.sin_pi⟩

theorem two_turns : Real.cos (4 * Real.pi / 2) = 1 ∧ Real.sin (4 * Real.pi / 2) = 0 := by
  rw [show 4 * Real.pi / 2 = 2 * Real.pi by ring]
  exact ⟨Real.cos_two_pi, Real.sin_two_pi⟩

def sx : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
def sy : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]
def sz : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

theorem pauli_commutator : sx * sy - sy * sx = (2 * Complex.I) • sz := by
  unfold sx sy sz
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- `(1 − iσ_x)(1 − iσ_z) = 1 − i(σ_x − σ_y + σ_z)` -/
theorem two_rotations : (1 - Complex.I • sx) * (1 - Complex.I • sz) = 1 - Complex.I • (sx - sy + sz) := by
  unfold sx sy sz
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

/-- `cos 60° = 1/2`: the composite angle is 120° -/
theorem composite_angle : Real.cos ((2 * Real.pi / 3) / 2) = 1 / 2 := by
  rw [show (2 * Real.pi / 3) / 2 = Real.pi / 3 by ring, Real.cos_pi_div_three]

/-- `j(j+1) = m(m−1)` with `m ≤ j` forces `m = −j` -/
theorem ladder_bottom (j m : ℝ) (h : j * (j + 1) = m * (m - 1)) (hm : m ≤ j) : m = -j := by
  have h2 : (j + m) * (j - m + 1) = 0 := by linarith [h, mul_comm j m]
  rcases mul_eq_zero.1 h2 with h3 | h3
  · linarith
  · exfalso; linarith

theorem products : 2 * 2 = 3 + 1 ∧ 3 * 2 = 4 + 2 := by constructor <;> norm_num

theorem pseudo_real (a b : ℂ) :
    sy * !![(starRingEnd ℂ) a, -b; (starRingEnd ℂ) b, a] * sy = U a b := by
  unfold sy U
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp [Complex.I_sq]

theorem character_product (t : ℝ) : (2 * Real.cos (t / 2)) ^ 2 = 1 + (1 + 2 * Real.cos t) := by
  have h2 := Real.cos_two_mul (t / 2)
  have e : 2 * (t / 2) = t := by ring
  rw [e] at h2
  linarith

theorem ladder_spin_one : (1 * (1 + 1) - 0 * (0 + 1) : ℝ) = 2 ∧ (1 * (1 + 1) - (-1) * (-1 + 1) : ℝ) = 2 ∧
    (1 * (1 + 1) - 1 * (1 + 1) : ℝ) = 0 := by norm_num

theorem character_norm : 1 / Real.pi * (∫ t in (0 : ℝ)..(2 * Real.pi), Real.sin t ^ 2) = 1 := by
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [integral_sin_sq]
  simp
  try field_simp

/-- 1/2·(1,1;1,−1)² = 1, so the square of `−i H` is `−1` -/
theorem hadamard_square : (!![1, 1; 1, -1] : Matrix (Fin 2) (Fin 2) ℤ) * !![1, 1; 1, -1] = !![2, 0; 0, 2] := by decide

theorem hopf_unit (a1 a2 b1 b2 : ℝ) (h : a1 ^ 2 + a2 ^ 2 + b1 ^ 2 + b2 ^ 2 = 1) :
    (2 * (a1 * b1 + a2 * b2)) ^ 2 + (2 * (a1 * b2 - a2 * b1)) ^ 2 + (a1 ^ 2 + a2 ^ 2 - b1 ^ 2 - b2 ^ 2) ^ 2 = 1 := by
  linear_combination (a1 ^ 2 + a2 ^ 2 + b1 ^ 2 + b2 ^ 2 + 1) * h

end

end WikiPhysics.SU2Group
