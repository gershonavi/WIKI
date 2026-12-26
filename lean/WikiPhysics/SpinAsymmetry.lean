import Mathlib

/-!
# Spin asymmetry

Theory:
* A = (N↑ - N↓)/(N↑ + N↓) and its Poisson error (δA)² = (1 - A²)/N, from 4 N↑ N↓ = N²(1 - A²).
* Γ1^p = (1/2)(4/9 Δu + 1/9 Δd + 1/9 Δs) = a3/12 + a8/36 + a0/9.
* Ellis–Jaffe (Δs = 0): Γ1^p = a3/12 + 5 a8/36 ≈ 0.201, ≈ 0.183 with the first-order QCD factor.

Experimental axiom: EMC 1988, Γ1^p = 0.126 ± 0.010 (stat) ± 0.015 (sys).
The bar used is the two errors combined in quadrature, ±0.018 (our combination).
Result: the Ellis–Jaffe value 0.185 is excluded at 1σ (and is more than 3σ away).
-/

namespace WikiPhysics.SpinAsymmetry

noncomputable section

def asym (Nu Nd : ℝ) : ℝ := (Nu - Nd) / (Nu + Nd)

/-- the key identity behind (δA)² = (1 - A²)/N -/
theorem four_product (Nu Nd : ℝ) (h : Nu + Nd ≠ 0) :
    4 * Nu * Nd = (Nu + Nd) ^ 2 * (1 - asym Nu Nd ^ 2) := by
  unfold asym
  field_simp
  ring

/-- the quadrature sum of the partial-derivative terms equals 4 N↑ N↓ / N³ -/
theorem error_formula (Nu Nd : ℝ) (h : Nu + Nd ≠ 0) :
    (2 * Nd / (Nu + Nd) ^ 2) ^ 2 * Nu + (2 * Nu / (Nu + Nd) ^ 2) ^ 2 * Nd
      = 4 * Nu * Nd / (Nu + Nd) ^ 3 := by
  field_simp
  ring

theorem example_asym : asym 10500 9500 = 0.05 := by unfold asym; norm_num

/-- Γ1 decomposition into flavour combinations -/
theorem gamma1_decomposition (du dd ds : ℝ) :
    (1 / 2) * (4 / 9 * du + 1 / 9 * dd + 1 / 9 * ds)
      = (du - dd) / 12 + (du + dd - 2 * ds) / 36 + (du + dd + ds) / 9 := by ring

def a3 : ℝ := 1.257
def F : ℝ := 1.257 * 0.632 / 1.632
def D : ℝ := 1.257 - F
def a8 : ℝ := 3 * F - D

def ellisJaffe : ℝ := a3 / 12 + 5 * a8 / 36

theorem ellisJaffe_bounds : 0.200 < ellisJaffe ∧ ellisJaffe < 0.201 := by
  unfold ellisJaffe a8 D F a3; constructor <;> norm_num

/-- EMC measurement of Γ1^p -/
axiom gamma1 : ℝ
axiom gamma1_bar : 0.108 ≤ gamma1 ∧ gamma1 ≤ 0.144

theorem ellisJaffe_corrected_excluded : gamma1 < 0.185 := by linarith [gamma1_bar.2]

theorem three_sigma : 3 * 0.018 < (0.185 : ℝ) - 0.126 := by norm_num

/-- flavour decomposition with a3 = 1.27, a8 = 0.58, a0 = 0.30 -/
theorem flavour_solution :
    let ds : ℝ := (0.30 - 0.58) / 3
    let du : ℝ := ((0.30 - ds) + 1.27) / 2
    let dd : ℝ := ((0.30 - ds) - 1.27) / 2
    du - dd = 1.27 ∧ du + dd - 2 * ds = 0.58 ∧ du + dd + ds = 0.30 := by
  norm_num

end

end WikiPhysics.SpinAsymmetry
