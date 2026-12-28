import WikiPhysics.Basic

/-!
# Stone's theorem on one-parameter unitary groups — משפט סטון

* No experimental axiom. The general theorem (unbounded generators) is NOT proved here; the article gives the proof.
* `phase_add`, `phase_norm`, `generator_deriv`: the one-dimensional case t ↦ e^{iat}.
* `rotation_add`, `generator_sq`: rotation matrices form a group, and the generator B has B² = −1.
* `shift_square`: the translation of x² by 3 from the Taylor series. `boundary`: e^{i(θ+2πn)} = e^{iθ}.
* `two_level`: |(1 + e^{−ix})/2|² = cos²(x/2), written with real and imaginary parts. `period`: h/(1 eV).
-/

namespace WikiPhysics.StoneTheorem

noncomputable section

def U (a t : ℝ) : ℂ := Complex.exp ((a * t : ℝ) * Complex.I)

theorem phase_add (a s t : ℝ) : U a (s + t) = U a s * U a t := by
  unfold U; rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem phase_norm (a t : ℝ) : ‖U a t‖ = 1 := by
  unfold U; exact Complex.norm_exp_ofReal_mul_I _

def Rot (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![Real.cos t, -Real.sin t; Real.sin t, Real.cos t]

theorem rotation_add (s t : ℝ) : Rot (s + t) = Rot s * Rot t := by
  unfold Rot
  rw [Real.cos_add, Real.sin_add]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

def B : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]

theorem generator_sq : B * B = -1 := by
  unfold B
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem rotation_exp (t : ℝ) : Rot t = Real.cos t • (1 : Matrix (Fin 2) (Fin 2) ℝ) + Real.sin t • B := by
  unfold Rot B
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem generator_deriv : HasDerivAt Real.sin 1 0 ∧ HasDerivAt Real.cos 0 0 := by
  constructor
  · simpa using Real.hasDerivAt_sin 0
  · simpa using Real.hasDerivAt_cos 0

theorem shift_square (x : ℝ) : x ^ 2 + 3 * (2 * x) + 3 ^ 2 / 2 * 2 = (x + 3) ^ 2 := by ring

theorem boundary (θ : ℝ) (n : ℤ) : Real.cos (θ + n * (2 * Real.pi)) = Real.cos θ ∧
    Real.sin (θ + n * (2 * Real.pi)) = Real.sin θ :=
  ⟨Real.cos_add_int_mul_two_pi θ n, Real.sin_add_int_mul_two_pi θ n⟩

theorem two_level (y : ℝ) :
    ((1 + Real.cos (2 * y)) / 2) ^ 2 + (Real.sin (2 * y) / 2) ^ 2 = Real.cos y ^ 2 := by
  have h := Real.sin_sq_add_cos_sq y
  rw [Real.cos_two_mul, Real.sin_two_mul]
  linear_combination Real.cos y ^ 2 * h

theorem period : (4.13e-15 : ℝ) < h / e ∧ h / e < (4.14e-15 : ℝ) := by
  unfold h e; constructor <;> norm_num

end

end WikiPhysics.StoneTheorem
