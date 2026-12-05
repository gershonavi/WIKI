import WikiPhysics.Basic

/-!
# Lie algebra extension

Checks for the Hebrew article "הרחבה של אלגברת לי":

* Virasoro: with `s(k) = k³ − k` and `l + m + n = 0`, the 2-cocycle identity
  `(l−m)s(l+m) + (m−n)s(m+n) + (n−l)s(n+l) = 0` holds; so does the linear one (`s(k) = k`);
* the linear cocycle is a coboundary: `δf(d_l, d_{−l}) = (l − (−l)) a = 2la`;
* `a(m) = αm + βm³` solves the difference equation `(m−1)a(m+1) − (m+2)a(m) + (2m+1)a(1) = 0`;
* the Virasoro cocycle vanishes on `m = 0, ±1` (the sl(2) subalgebra is not extended);
* Witt ↔ sl(2): with `d₀ ↔ H/2`, `d₋₁ ↔ X`, `d₁ ↔ −Y` the brackets `[d₀,d₋₁] = d₋₁`, `[d₀,d₁] = −d₁`,
  `[d₁,d₋₁] = 2d₀` hold as 2×2 matrices; with `d₀ ↔ H` the first one fails (`[H,X] = 2X`);
* loop algebra: if the invariant form gives the same value k to all three cyclic terms, the
  Kac–Moody cocycle sum `l k + m k + n k` vanishes when `l + m + n = 0`;
* Heisenberg algebra as a central extension of ℝ²: the bracket lands in the centre, so all double
  brackets vanish and the Jacobi identity holds;
* anomaly cancellation: `D − 26 = 0` and `(3/2)D − 15 = 0` give D = 26 and D = 10.
-/

namespace WikiPhysics.LieAlgebraExtension

def s3 (k : ℤ) : ℤ := k ^ 3 - k

theorem virasoro_cocycle (l m : ℤ) :
    (l - m) * s3 (l + m) + (m - (-l - m)) * s3 (m + (-l - m)) + ((-l - m) - l) * s3 ((-l - m) + l) = 0 := by
  unfold s3; ring

theorem linear_cocycle (l m : ℤ) :
    (l - m) * (l + m) + (m - (-l - m)) * (m + (-l - m)) + ((-l - m) - l) * ((-l - m) + l) = 0 := by
  ring

theorem linear_is_coboundary (l a : ℤ) : (l - (-l)) * a = 2 * l * a := by ring

theorem difference_equation (α β m : ℚ) :
    (m - 1) * (α * (m + 1) + β * (m + 1) ^ 3) - (m + 2) * (α * m + β * m ^ 3) +
      (2 * m + 1) * (α * 1 + β * 1 ^ 3) = 0 := by
  ring

theorem sl2_unextended : s3 0 = 0 ∧ s3 1 = 0 ∧ s3 (-1) = 0 := by
  unfold s3; norm_num

def H : Matrix (Fin 2) (Fin 2) ℚ := !![1, 0; 0, -1]
def X : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; 0, 0]
def Y : Matrix (Fin 2) (Fin 2) ℚ := !![0, 0; 1, 0]

/-- Images of `d₀, d₋₁, d₁`. -/
def D0 : Matrix (Fin 2) (Fin 2) ℚ := (1 / 2 : ℚ) • H
def Dm1 : Matrix (Fin 2) (Fin 2) ℚ := X
def Dp1 : Matrix (Fin 2) (Fin 2) ℚ := -Y

theorem witt_sl2_1 : D0 * Dm1 - Dm1 * D0 = Dm1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [D0, Dm1, H, X, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

theorem witt_sl2_2 : D0 * Dp1 - Dp1 * D0 = -Dp1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [D0, Dp1, H, Y, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

theorem witt_sl2_3 : Dp1 * Dm1 - Dm1 * Dp1 = 2 • D0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [D0, Dp1, Dm1, H, X, Y, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- With `d₀ ↔ H` (no factor ½) the relation `[d₀, d₋₁] = d₋₁` fails. -/
theorem witt_sl2_without_half : H * X - X * H ≠ X := by
  intro h
  have := congr_fun (congr_fun h 0) 1
  simp [H, X, Matrix.mul_apply, Fin.sum_univ_two] at this

theorem kac_moody_cocycle (l m n k : ℤ) (h : l + m + n = 0) : l * k + m * k + n * k = 0 := by
  have : l * k + m * k + n * k = (l + m + n) * k := by ring
  rw [this, h, zero_mul]

/-- Heisenberg algebra on ℝ³ = (x, p, c): the bracket is `(0, 0, x₁p₂ − p₁x₂)`. -/
def hbr (a b : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (0, 0, a.1 * b.2.1 - a.2.1 * b.1)

theorem heisenberg_double (a b c : ℝ × ℝ × ℝ) : hbr a (hbr b c) = (0, 0, 0) := by
  simp [hbr]

theorem heisenberg_jacobi (a b c : ℝ × ℝ × ℝ) :
    hbr a (hbr b c) + hbr b (hbr c a) + hbr c (hbr a b) = (0, 0, 0) := by
  simp [hbr]

theorem heisenberg_antisymm (a b : ℝ × ℝ × ℝ) : hbr a b = -hbr b a := by
  simp [hbr] <;> ring

theorem bosonic_dimension (D : ℚ) (h : D - 26 = 0) : D = 26 := by linarith

theorem super_dimension (D : ℚ) (h : 3 / 2 * D - 15 = 0) : D = 10 := by linarith

end WikiPhysics.LieAlgebraExtension
