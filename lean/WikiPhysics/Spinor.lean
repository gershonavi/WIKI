import WikiPhysics.Basic

/-!
# Spinor — worked identities and numbers

* 3D: the traceless Hermitian matrix [[x, z], [z̄, −x]] has −det = x² + |z|² (real form);
* 2D Clifford algebra Cℓ₂,₀ in real 2×2 matrices: σ₁² = σ₂² = 1, B = σ₁σ₂ with B² = −1,
  and (1 − B) σ₁ (1 + B) = 2σ₂, (1 − B) σ₂ (1 + B) = −2σ₁ (a 90° vector rotation from a γ that
  turns spinors by 45°);
* e^{iπ} = −1: a 2π rotation multiplies spinors by −1;
* number of spinor components 2^⌊n/2⌋ and the factor 16 of Bott periodicity;
* Rauch et al. (1975): period 144 ± 8 G·cm, against the spinor prediction 4πv/γ_n ≈ 149 G·cm.
-/

namespace WikiPhysics.Spinor

/-- −det [[x, u+iv], [u−iv, −x]] = x² + u² + v², written with real numbers. -/
theorem neg_det_traceless (x u v : ℝ) : -(x * (-x) - (u ^ 2 + v ^ 2)) = x ^ 2 + u ^ 2 + v ^ 2 := by
  ring

def σ₁ : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
def σ₂ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
/-- B = σ₁σ₂. -/
def B : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]
/-- 1 − B and 1 + B written out. -/
def P : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; -1, 1]
def Q : Matrix (Fin 2) (Fin 2) ℝ := !![1, -1; 1, 1]

theorem B_def : σ₁ * σ₂ = B := by
  unfold σ₁ σ₂ B; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem B_sq : B * B = !![-1, 0; 0, -1] := by
  unfold B; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem anticommute : σ₁ * σ₂ = -(σ₂ * σ₁) := by
  unfold σ₁ σ₂; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem rotate_σ₁ : P * σ₁ * Q = !![2, 0; 0, -2] := by
  unfold P σ₁ Q; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

theorem rotate_σ₂ : P * σ₂ * Q = !![0, -2; -2, 0] := by
  unfold P σ₂ Q; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- A full turn multiplies a spinor by e^{iπ} = −1. -/
theorem full_turn : Complex.exp (Real.pi * Complex.I) = -1 := by
  have := Complex.exp_pi_mul_I
  simpa using this

/-- Spinor components: 2^⌊n/2⌋ for n = 3, 4, 10, 11. -/
theorem components : 2 ^ (3 / 2) = 2 ∧ 2 ^ (4 / 2) = 4 ∧ 2 ^ (10 / 2) = 32 ∧ 2 ^ (11 / 2) = 32 := by
  decide

/-- Bott: adding 8 dimensions multiplies the spinor size by 16. -/
theorem bott (n : ℕ) : 2 ^ ((n + 8) / 2) = 16 * 2 ^ (n / 2) := by
  have : (n + 8) / 2 = n / 2 + 4 := by omega
  rw [this, pow_add]; ring

/-- Spinor prediction for the 4π field integral at λ = 1.82 Å (v ∈ (2173, 2175) m/s), in G·cm
(1 T·m = 10⁶ G·cm): ∈ (149.0, 149.2). -/
theorem period_pred (v : ℝ) (h1 : 2173 < v) (h2 : v < 2175) :
    (149.0 : ℝ) < 4 * Real.pi * v / 1.83247171e8 * 1e6 ∧ 4 * Real.pi * v / 1.83247171e8 * 1e6 < 149.2 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  constructor <;> nlinarith

/-- Rauch, Zeilinger, Badurek, Wilfing, Bauspiess & Bonse (1975): period (144 ± 8) G·cm. -/
axiom period : ℝ
axiom period_measured : (pm 144 8).mem period

theorem spinor_within_error_bar (v : ℝ) (h1 : 2173 < v) (h2 : v < 2175) :
    (pm 144 8).mem (4 * Real.pi * v / 1.83247171e8 * 1e6) := by
  obtain ⟨a, b⟩ := period_pred v h1 h2
  constructor
  · change (144 : ℝ) - 8 ≤ _; linarith
  · change _ ≤ (144 : ℝ) + 8; linarith

/-- A vector-like object (period 2π, half the field: < 74.6 G·cm) is excluded. -/
theorem vector_excluded (v : ℝ) (h1 : 2173 < v) (h2 : v < 2175) :
    ¬ (pm 144 8).mem (4 * Real.pi * v / 1.83247171e8 * 1e6 / 2) := by
  obtain ⟨_, b⟩ := period_pred v h1 h2
  rintro ⟨c, _⟩
  change (144 : ℝ) - 8 ≤ _ at c
  linarith

end WikiPhysics.Spinor
