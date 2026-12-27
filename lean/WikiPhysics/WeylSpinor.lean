import WikiPhysics.Basic

/-!
# Weyl spinor (ספינור ויל)

**Experimental axiom**: `R = Γ(π→eν)/Γ(π→μν) = (1.2327 ± 0.0023) × 10⁻⁴` (PDG).
* Without helicity suppression the ratio would exceed 5: excluded.
* The tree-level helicity formula gives 1.283 × 10⁻⁴: it is **outside** the bar, 4 % high, because photon
  corrections are missing; the corrected theoretical value from the literature, 1.2352 × 10⁻⁴,
  is quoted in the article and lies 1.1 standard deviations away (shown below).
Also: the determinant of the coordinate matrix, a boost at 0.6c, the null current of a spinor,
`(σ·p)² = p²`, energy–momentum relation with mass, the chirality fraction `(1 ∓ v/c)/2`.
The phase-space factor in the pion rate is taken as given.
-/

namespace WikiPhysics.WeylSpinor

open Real Matrix

noncomputable section

/-! ## Geometry -/

def X (t x y z : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(t : ℂ) + z, (x : ℂ) - Complex.I * y; (x : ℂ) + Complex.I * y, (t : ℂ) - z]
theorem det_X (t x y z : ℝ) : (X t x y z).det = (t : ℂ) ^ 2 - x ^ 2 - y ^ 2 - z ^ 2 := by
  unfold X
  rw [Matrix.det_fin_two_of]
  linear_combination ((y : ℂ) ^ 2) * Complex.I_sq
/-- `X → M X M†` keeps the interval when `det M = 1` -/
theorem interval_preserved (M A : Matrix (Fin 2) (Fin 2) ℂ) (h : M.det = 1) :
    (M * A * M.conjTranspose).det = A.det := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, h]; simp
theorem sigma_dot_p_sq (px py pz : ℝ) :
    X 0 px py pz * X 0 px py pz = ((px : ℂ) ^ 2 + py ^ 2 + pz ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  unfold X
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination (-(py : ℂ) ^ 2) * Complex.I_sq
  · ring
  · ring
  · linear_combination (-(py : ℂ) ^ 2) * Complex.I_sq

/-- boost at 0.6c: `e^{2η} = 1.6/0.4 = 4`, so `t+z = 2`, `t−z = 1/2` -/
theorem boost_example : (1.6 : ℝ) / 0.4 = 2 ^ 2 ∧ ((2 : ℝ) + 1 / 2) / 2 = 1.25 ∧ ((2 : ℝ) - 1 / 2) / 2 = 0.75 ∧
    (0.75 : ℝ) / 1.25 = 0.6 := by norm_num

/-- the current of `(a, b)`, `a = a1 + i a2`, `b = b1 + i b2`, is light-like -/
theorem null_current (a1 a2 b1 b2 : ℝ) :
    (2 * (a1 * b1 + a2 * b2)) ^ 2 + (2 * (a1 * b2 - a2 * b1)) ^ 2
      + (a1 ^ 2 + a2 ^ 2 - b1 ^ 2 - b2 ^ 2) ^ 2 = (a1 ^ 2 + a2 ^ 2 + b1 ^ 2 + b2 ^ 2) ^ 2 := by ring
theorem null_example : (4 : ℤ) ^ 2 + 0 ^ 2 + (-3) ^ 2 = 5 ^ 2 := by norm_num

/-! ## Mass -/

/-- `(E − hp) r = m l`, `(E + hp) l = m r` have a non-zero solution only if `E² = p² + m²` -/
theorem mass_shell (E p m r l s : ℝ) (hs : s ^ 2 = 1) (hr : r ≠ 0)
    (h1 : (E - s * p) * r = m * l) (h2 : (E + s * p) * l = m * r) : E ^ 2 = p ^ 2 + m ^ 2 := by
  have h3 : (E ^ 2 - p ^ 2 - m ^ 2) * r = 0 := by
    linear_combination (E + s * p) * h1 + m * h2 - p ^ 2 * r * hs * (-1)
  have h4 := (mul_eq_zero.mp h3).resolve_right hr
  linarith
/-- share of the left-handed component for helicity `s` -/
theorem left_share (E p m l r s : ℝ) (hs : s ^ 2 = 1) (hE : E ≠ 0) (hm : E ^ 2 = p ^ 2 + m ^ 2)
    (h1 : (E - s * p) * r = m * l) (hn : m ≠ 0) (hr : l ^ 2 + r ^ 2 = 1) :
    l ^ 2 = (1 - s * (p / E)) / 2 := by
  have h2 : m ^ 2 * l ^ 2 = (E - s * p) ^ 2 * r ^ 2 := by rw [← mul_pow, ← mul_pow, h1]
  have h3 : r ^ 2 = 1 - l ^ 2 := by linarith
  have h4 : (m ^ 2 + (E - s * p) ^ 2) * l ^ 2 = (E - s * p) ^ 2 := by rw [h3] at h2; linarith
  have h5 : m ^ 2 = (E - s * p) * (E + s * p) := by linear_combination -hm - p ^ 2 * hs * (-1)
  have hne : E - s * p ≠ 0 := by
    intro hc; rw [hc, zero_mul] at h5; exact hn (pow_eq_zero_iff (two_ne_zero) |>.mp h5)
  have h6 : (E - s * p) * (2 * E * l ^ 2) = (E - s * p) * (E - s * p) := by
    rw [h5] at h4; linear_combination h4
  have h7 := mul_left_cancel₀ hne h6
  field_simp
  linarith
theorem beta_polarisation (v : ℝ) : (1 - v) / 2 - (1 + v) / 2 = -v := by ring

/-! ## Pion decay -/

axiom Rpi : ℝ
axiom Rpi_bar : (pm 1.2327e-4 0.0023e-4).mem Rpi
def me : ℝ := 0.51099895
def mmu : ℝ := 105.6583755
def mpi : ℝ := 139.57039
def phase : ℝ := ((mpi ^ 2 - me ^ 2) / (mpi ^ 2 - mmu ^ 2)) ^ 2
def tree : ℝ := (me / mmu) ^ 2 * phase
theorem phase_value : |phase - 5.487| < 0.001 := by
  unfold phase mpi me mmu; rw [abs_lt]; constructor <;> norm_num
theorem tree_value : |tree - 1.2834e-4| < 0.0002e-4 := by
  unfold tree phase mpi me mmu; rw [abs_lt]; constructor <;> norm_num
theorem no_suppression_excluded : 40000 * Rpi < phase := by
  have h1 := Rpi_bar.2
  have h2 := (abs_lt.mp phase_value).1
  norm_num at h1 h2 ⊢; linarith
/-- the lowest order is 3 to 5 % high -/
theorem tree_outside_error_bar : 1.03 * Rpi < tree ∧ tree < 1.05 * Rpi := by
  have h1 := Rpi_bar.1; have h2 := Rpi_bar.2
  have h3 := (abs_lt.mp tree_value).1; have h4 := (abs_lt.mp tree_value).2
  norm_num at h1 h2 h3 h4 ⊢
  constructor <;> linarith
theorem corrected_close : (1.2352e-4 - 1.2327e-4 : ℝ) / 0.0023e-4 < 1.1 := by norm_num
/-- `1 − p/E = 2 m²/(M² + m²)` in a two-body decay to a massless partner -/
theorem helicity_factor (M m : ℝ) (hM : M ≠ 0) :
    1 - ((M ^ 2 - m ^ 2) / (2 * M)) / ((M ^ 2 + m ^ 2) / (2 * M)) = 2 * m ^ 2 / (M ^ 2 + m ^ 2) := by
  have h : M ^ 2 + m ^ 2 ≠ 0 := by positivity
  field_simp
  ring

/-- Weyl spinors in one generation: quarks 2 × 3 × 2, electron 2, neutrino 1 -/
theorem generation_count : 2 * 3 * 2 + 2 + 1 = 15 := by norm_num

end

end WikiPhysics.WeylSpinor
