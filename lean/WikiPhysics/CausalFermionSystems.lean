import WikiPhysics.Basic

/-!
# Causal fermion systems (מערכות פרמיונים סיבתיות)

**No experimental axiom.** The theory of causal fermion systems makes no quantitative
prediction that is compared with a measurement in the article. The file checks the worked
example of spin dimension `n = 1` (operators on `ℂ²`, here with real entries):
`x = diag(1, −1)` and `y = [[1+γ, β], [β, −1+γ]]`.
* `x y = [[1+γ, β], [−β, 1−γ]]`, with trace 2 and determinant `1 − γ² + β²`;
* `y` has one positive and one negative eigenvalue (it lies in `F`) iff `det y < 0`, i.e.
  `γ² < 1 + β²`;
* the discriminant of the characteristic polynomial of `x y` is `4(γ² − β²)`: real
  eigenvalues (timelike or boundary) iff `γ² ≥ β²`, and for `γ² < β²` the polynomial has no
  real root, so the eigenvalues are a complex-conjugate pair of equal modulus (spacelike);
* for `0 ≤ γ² − β² < 1` the eigenvalues `1 ± √(γ² − β²)` are positive and the Lagrangian
  `L = (1/(4n)) Σᵢⱼ (|λᵢ| − |λⱼ|)² = (|λ₁| − |λ₂|)²/2` equals `2(γ² − β²)`;
* in general for `n = 1`, `L ≥ 0` with equality iff `|λ₁| = |λ₂|`.
-/

namespace WikiPhysics.CausalFermionSystems

open Matrix

theorem product (γ β : ℝ) :
    !![(1:ℝ), 0; 0, -1] * !![1 + γ, β; β, -1 + γ] = !![1 + γ, β; -β, 1 - γ] := by
  rw [Matrix.mul_fin_two]; congr 1 <;> ring_nf

theorem trace_xy (γ β : ℝ) : Matrix.trace !![1 + γ, β; -β, 1 - γ] = 2 := by
  rw [Matrix.trace_fin_two_of]; ring

theorem det_xy (γ β : ℝ) : Matrix.det !![1 + γ, β; -β, 1 - γ] = 1 - γ ^ 2 + β ^ 2 := by
  rw [Matrix.det_fin_two_of]; ring

theorem y_in_F_iff (γ β : ℝ) :
    Matrix.det !![1 + γ, β; β, -1 + γ] < 0 ↔ γ ^ 2 < 1 + β ^ 2 := by
  rw [Matrix.det_fin_two_of]; constructor <;> intro h <;> nlinarith

theorem discriminant (γ β : ℝ) : (2:ℝ) ^ 2 - 4 * (1 - γ ^ 2 + β ^ 2) = 4 * (γ ^ 2 - β ^ 2) := by ring

/-- Spacelike case: no real eigenvalue. -/
theorem no_real_root (γ β l : ℝ) (h : γ ^ 2 < β ^ 2) : l ^ 2 - 2 * l + (1 - γ ^ 2 + β ^ 2) ≠ 0 := by
  intro h0; nlinarith [sq_nonneg (l - 1)]

/-- Timelike case: the roots are `1 ± √(γ² − β²)`. -/
theorem roots (γ β : ℝ) (h : β ^ 2 ≤ γ ^ 2) (s : ℝ) (hs : s = Real.sqrt (γ ^ 2 - β ^ 2)) :
    (1 + s) ^ 2 - 2 * (1 + s) + (1 - γ ^ 2 + β ^ 2) = 0 ∧
      (1 - s) ^ 2 - 2 * (1 - s) + (1 - γ ^ 2 + β ^ 2) = 0 := by
  have h2 : s ^ 2 = γ ^ 2 - β ^ 2 := by rw [hs, Real.sq_sqrt (by linarith)]
  constructor <;> nlinarith [h2]

/-- Lagrangian of spin dimension one: `(1/4) Σᵢⱼ (|λᵢ|−|λⱼ|)² = (|λ₁|−|λ₂|)²/2`. -/
theorem lagrangian_n1 (a b : ℝ) :
    1 / 4 * ((|a| - |a|) ^ 2 + (|a| - |b|) ^ 2 + (|b| - |a|) ^ 2 + (|b| - |b|) ^ 2) =
      (|a| - |b|) ^ 2 / 2 := by ring

theorem lagrangian_nonneg (a b : ℝ) : 0 ≤ (|a| - |b|) ^ 2 / 2 := by positivity

theorem lagrangian_zero_iff (a b : ℝ) : (|a| - |b|) ^ 2 / 2 = 0 ↔ |a| = |b| := by
  constructor
  · intro h
    have : (|a| - |b|) ^ 2 = 0 := by linarith
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    linarith
  · intro h; rw [h]; ring

/-- In the timelike example `L = 2(γ² − β²)`. -/
theorem lagrangian_example (γ β : ℝ) (h : β ^ 2 ≤ γ ^ 2) (h1 : γ ^ 2 - β ^ 2 < 1) :
    (|1 + Real.sqrt (γ ^ 2 - β ^ 2)| - |1 - Real.sqrt (γ ^ 2 - β ^ 2)|) ^ 2 / 2 = 2 * (γ ^ 2 - β ^ 2) := by
  have hs0 : 0 ≤ Real.sqrt (γ ^ 2 - β ^ 2) := Real.sqrt_nonneg _
  have hs1 : Real.sqrt (γ ^ 2 - β ^ 2) < 1 := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith
  have h2 : Real.sqrt (γ ^ 2 - β ^ 2) ^ 2 = γ ^ 2 - β ^ 2 := Real.sq_sqrt (by linarith)
  rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]
  nlinarith [h2]

end WikiPhysics.CausalFermionSystems
