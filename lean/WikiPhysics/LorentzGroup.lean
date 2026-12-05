import WikiPhysics.Basic

/-!
# The Lorentz group (חבורת לורנץ)

* From Λᵀ η Λ = η: (det Λ)² = 1 and (Λ⁰₀)² ≥ 1 — the four components.
* P and T are Lorentz transformations with determinant −1, PT has determinant +1.
* Lie algebra: the explicit 6-parameter matrices satisfy Xᵀη + ηX = 0.
* Two boost generators do not commute: [K_x, K_y] is a rotation generator.
* Null rotations (parabolic) preserve the metric, fix a null vector, and form a group ≅ ℝ.
* Weyl map: det [[t+z, x−iy], [x+iy, t−z]] = t² − x² − y² − z².
* Hyperbolic element: light-cone scaling e^{±η} is the boost with cosh η, sinh η.
* Elliptic element: S = diag(e^{iθ/2}, e^{−iθ/2}) acting by S X S† sends x − iy ↦ e^{iθ}(x − iy).
* For 2×2 matrices, Sᵀ ω S = det S · ω, so SL(2, ℂ) = Sp(2, ℂ).
* Aberration: tan²(θ'/2) = (1−β)/(1+β) · tan²(θ/2) — a pure dilation of the stereographic sky.
-/

namespace WikiPhysics.LorentzGroup

open Matrix

/-- η = diag(1, −1, −1, −1). -/
def eta : Matrix (Fin 4) (Fin 4) ℝ := diagonal ![1, -1, -1, -1]

theorem det_eta : eta.det = -1 := by
  simp [eta, det_diagonal, Fin.prod_univ_four]

/-- Every Lorentz transformation has determinant ±1. -/
theorem det_sq (Λ : Matrix (Fin 4) (Fin 4) ℝ) (h : Λᵀ * eta * Λ = eta) : Λ.det ^ 2 = 1 := by
  have := congrArg Matrix.det h
  rw [det_mul, det_mul, det_transpose, det_eta] at this
  nlinarith

/-- (Λ⁰₀)² = 1 + Σ (Λⁱ₀)² ≥ 1: either Λ⁰₀ ≥ 1 (orthochronous) or Λ⁰₀ ≤ −1. -/
theorem time_component (Λ : Matrix (Fin 4) (Fin 4) ℝ) (h : Λᵀ * eta * Λ = eta) :
    1 ≤ Λ 0 0 ^ 2 := by
  have h00 := congrFun (congrFun h 0) 0
  simp [eta, Matrix.mul_apply, Fin.sum_univ_four, Matrix.diagonal_apply] at h00
  nlinarith [sq_nonneg (Λ 1 0), sq_nonneg (Λ 2 0), sq_nonneg (Λ 3 0)]

def P : Matrix (Fin 4) (Fin 4) ℝ := diagonal ![1, -1, -1, -1]
def T : Matrix (Fin 4) (Fin 4) ℝ := diagonal ![-1, 1, 1, 1]

theorem P_lorentz : Pᵀ * eta * P = eta := by
  simp only [P, eta, diagonal_transpose, diagonal_mul_diagonal]
  congr 1; funext i; fin_cases i <;> norm_num

theorem T_lorentz : Tᵀ * eta * T = eta := by
  simp only [T, eta, diagonal_transpose, diagonal_mul_diagonal]
  congr 1; funext i; fin_cases i <;> norm_num

theorem det_P : P.det = -1 := by simp [P, det_diagonal, Fin.prod_univ_four]
theorem det_T : T.det = -1 := by simp [T, det_diagonal, Fin.prod_univ_four]
theorem det_PT : (P * T).det = 1 := by rw [det_mul, det_P, det_T]; norm_num

/-! ## The Lie algebra so(1,3) -/

def gen (a b c d e f : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, a, b, c; a, 0, d, e; b, -d, 0, f; c, -e, -f, 0]

theorem gen_in_algebra (a b c d e f : ℝ) :
    (gen a b c d e f)ᵀ * eta + eta * gen a b c d e f = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gen, eta, Matrix.mul_apply, Fin.sum_univ_four, Matrix.diagonal_apply]

def Kx : Matrix (Fin 4) (Fin 4) ℝ := gen 1 0 0 0 0 0
def Ky : Matrix (Fin 4) (Fin 4) ℝ := gen 0 1 0 0 0 0
/-- Rotation generator in the x–y plane. -/
def Rz : Matrix (Fin 4) (Fin 4) ℝ := gen 0 0 0 1 0 0

/-- Two boosts in different directions do not commute: their commutator is a rotation
(the infinitesimal origin of Thomas precession). -/
theorem boost_commutator : Kx * Ky - Ky * Kx = Rz := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Kx, Ky, Rz, gen, Matrix.mul_apply, Fin.sum_univ_four]

/-! ## Null rotations, in the (t, x, z) block -/

def eta3 : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, -1, 0; 0, 0, -1]

noncomputable def nullRot (a : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 + a ^ 2 / 2, a, -(a ^ 2 / 2); a, 1, -a; a ^ 2 / 2, a, 1 - a ^ 2 / 2]

theorem nullRot_lorentz (a : ℝ) : (nullRot a)ᵀ * eta3 * nullRot a = eta3 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [nullRot, eta3, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- It fixes the null vector (1, 0, 1): the photon moving along z does not notice it. -/
theorem nullRot_fixes (a : ℝ) : Matrix.mulVec (nullRot a) ![1, 0, 1] = ![1, 0, 1] := by
  ext i
  fin_cases i <;> simp [nullRot, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- One-parameter group ≅ (ℝ, +) — not SO(0,1). -/
theorem nullRot_add (a b : ℝ) : nullRot a * nullRot b = nullRot (a + b) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [nullRot, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-! ## SL(2, ℂ) and the spinor map -/

/-- det of the Weyl matrix is the interval. -/
theorem weyl_det (t x y z : ℂ) :
    (!![t + z, x - y * Complex.I; x + y * Complex.I, t - z] : Matrix (Fin 2) (Fin 2) ℂ).det
      = t ^ 2 - x ^ 2 - y ^ 2 - z ^ 2 := by
  rw [Matrix.det_fin_two_of]
  linear_combination y ^ 2 * Complex.I_sq

/-- Hyperbolic element: t ± z scale by e^{±η}; this is the boost along z. -/
theorem hyperbolic_boost (η t z : ℝ) :
    (Real.exp η * (t + z) + Real.exp (-η) * (t - z)) / 2 = Real.cosh η * t + Real.sinh η * z ∧
    (Real.exp η * (t + z) - Real.exp (-η) * (t - z)) / 2 = Real.sinh η * t + Real.cosh η * z := by
  rw [Real.cosh_eq, Real.sinh_eq]
  constructor <;> ring

/-- Elliptic element: (cos θ + i sin θ)(x − iy) = x' − i y' with
x' = x cos θ + y sin θ, y' = −x sin θ + y cos θ. -/
theorem elliptic_rotation (c s x y : ℂ) :
    (c + s * Complex.I) * (x - y * Complex.I)
      = (x * c + y * s) - (-x * s + y * c) * Complex.I := by
  linear_combination (-y * s) * Complex.I_sq

def omega : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]

/-- Sᵀ ω S = (det S) ω: SL(2, ℂ) preserves the spinor product u₁v₂ − u₂v₁. -/
theorem symplectic (S : Matrix (Fin 2) (Fin 2) ℂ) : Sᵀ * omega * S = S.det • omega := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [omega, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two] <;> ring

/-! ## Aberration of the night sky -/

/-- With cos θ' = (cos θ + β)/(1 + β cos θ):
(1 − cos θ')/(1 + cos θ') = (1−β)/(1+β) · (1 − cos θ)/(1 + cos θ). -/
theorem aberration_dilation (β C : ℝ) (h1 : 1 + β * C ≠ 0) (h2 : 1 + β ≠ 0) (h3 : 1 + C ≠ 0) :
    (1 - (C + β) / (1 + β * C)) / (1 + (C + β) / (1 + β * C))
      = (1 - β) / (1 + β) * ((1 - C) / (1 + C)) := by
  have e1 : 1 - (C + β) / (1 + β * C) = (1 - β) * (1 - C) / (1 + β * C) := by
    rw [eq_div_iff h1, sub_mul, div_mul_cancel₀ _ h1]; ring
  have e2 : 1 + (C + β) / (1 + β * C) = (1 + β) * (1 + C) / (1 + β * C) := by
    rw [eq_div_iff h1, add_mul, div_mul_cancel₀ _ h1]; ring
  rw [e1, e2, div_div_div_cancel_right₀ h1, div_mul_div_comm]

/-- β = 0.8 gives the factor 1/9 on tan²(θ/2), i.e. a dilation by 1/3. -/
theorem aberration_08 : (1 - 0.8 : ℝ) / (1 + 0.8) = 1 / 9 := by norm_num

end WikiPhysics.LorentzGroup
