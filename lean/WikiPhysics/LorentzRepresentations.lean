import WikiPhysics.Basic

/-!
# Representation theory of the Lorentz group — worked numbers
-/

namespace WikiPhysics.LorentzRepresentations

open Complex

/-- The Hermitian matrix X = [[t+z, x - iy], [x + iy, t - z]] has determinant t² - x² - y² - z²:
the Minkowski interval. -/
theorem hermitian_det (t x y z : ℝ) :
    ((t : ℂ) + z) * (t - z) - (x - y * I) * (x + y * I) = (t : ℂ) ^ 2 - x ^ 2 - y ^ 2 - z ^ 2 := by
  linear_combination (y : ℂ) ^ 2 * I_sq

/-- The SL(2,C) boost diag(e^{φ/2}, e^{-φ/2}) multiplies t+z by e^φ and t-z by e^{-φ};
the product (the determinant when x = y = 0) is unchanged. -/
theorem boost_preserves (φ t z : ℝ) :
    (Real.exp φ * (t + z)) * (Real.exp (-φ) * (t - z)) = (t + z) * (t - z) := by
  have h : Real.exp φ * Real.exp (-φ) = 1 := by rw [← Real.exp_add]; simp
  calc (Real.exp φ * (t + z)) * (Real.exp (-φ) * (t - z))
      = (Real.exp φ * Real.exp (-φ)) * ((t + z) * (t - z)) := by ring
    _ = (t + z) * (t - z) := by rw [h, one_mul]

/-- The matrix q = [[-1, 1], [0, -1]] (not an exponential) is the product of the
exponentials [[1, -1], [0, 1]] and -I. -/
def u : Matrix (Fin 2) (Fin 2) ℤ := !![1, -1; 0, 1]
def mI : Matrix (Fin 2) (Fin 2) ℤ := !![-1, 0; 0, -1]
def q : Matrix (Fin 2) (Fin 2) ℤ := !![-1, 1; 0, -1]

theorem q_factorization : u * mI = q := by
  unfold u mI q
  rw [Matrix.mul_fin_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Dimensions (2m+1)(2n+1) and their SO(3) content, written with 2m, 2n:
(½,½): 1 + 3 = 4;  (1,½): 2 + 4 = 6;  (1,1): 1 + 3 + 5 = 9;  (3/2,3/2): 1+3+5+7 = 16. -/
theorem dims : (2 * 1 : ℕ) * 2 = 1 + 3 ∧ (3 : ℕ) * 2 = 2 + 4 ∧ (3 : ℕ) * 3 = 1 + 3 + 5 ∧
    (4 : ℕ) * 4 = 1 + 3 + 5 + 7 := by
  refine ⟨rfl, rfl, rfl, rfl⟩

/-- Clifford algebra of spacetime: 1 + 1 + 4 + 4 + 6 = 16 = 4². -/
theorem clifford_count : (1 : ℕ) + 1 + 4 + 4 + 6 = 4 ^ 2 := rfl

/-- Casimir values C₁ = 2(m(m+1) + n(n+1)), C₂ = m(m+1) - n(n+1). -/
theorem casimirs :
    (2 * ((1/2 : ℚ) * (3/2) + 0) = 3/2) ∧ ((1/2 : ℚ) * (3/2) - 0 = 3/4) ∧
    (2 * ((1/2 : ℚ) * (3/2) + (1/2) * (3/2)) = 3) ∧ ((1/2 : ℚ) * (3/2) - (1/2) * (3/2) = 0) := by
  norm_num

/-- Electromagnetic invariants: (E + iB)·(E + iB) = (E² - B²) + 2i E·B, component-wise in one dimension. -/
theorem em_invariant (E B : ℝ) : ((E : ℂ) + B * I) ^ 2 = (E ^ 2 - B ^ 2 : ℝ) + (2 * E * B : ℝ) * I := by
  push_cast
  linear_combination (B : ℂ) ^ 2 * I_sq

/-- Rauch et al. (1978), neutron interferometry: precession angle (degrees) for which the
spinor returns to itself. -/
axiom alpha_4pi : ℝ
axiom alpha_4pi_measured : (pm 716.8 3.8).mem alpha_4pi

/-- Spin ½ — the (½,0) ⊕ (0,½) representation is double-valued on SO(3; 1): period 720°. -/
theorem spinor_within_error_bar : (pm 716.8 3.8).mem 720 := by constructor <;> norm_num

/-- A single-valued (vector-like) representation would return after 360°: excluded. -/
theorem vector_excluded : ¬ (pm 716.8 3.8).mem 360 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

end WikiPhysics.LorentzRepresentations
