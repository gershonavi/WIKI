import Mathlib

/-!
# Leptogenesis — לפטוגנזה

* `sphaleron_conversion`: the chemical-potential equations of the Standard Model with three generations and one
  Higgs doublet give 79·B = 28·(B − L).
* `cp_interference`: |c₁+c₂I|² − |c̄₁+c̄₂I|² = −4 Im(c̄₁c₂) Im I, written with real and imaginary parts;
  `cp_example`.
* `seesaw`: 174²/6e14 GeV is about 0.05 eV.
* `davidson_ibarra`: the bound at M₁ = 10¹⁰ GeV is between 9.8e-7 and 9.9e-7.
* `equilibrium_mass`: m* between 1.06e-3 and 1.08e-3 eV.
* `required_product`, `mass_bound_order`: from the measured baryon density, ε·κ lies between 6.2e-8 and
  6.4e-8, and M₁ above 6e8 GeV is needed even for κ = 1.

One experimental axiom: Ω_b h² = 0.02237 ± 0.00015 (Planck 2018, published bar, quoted from memory).
The bound on ε, the abundance 3.90e-3 and the factors 2.739e-8 and 7.04 are standard inputs, not derived
in this file. Nothing here shows that leptogenesis actually happened.
-/

namespace WikiPhysics.Leptogenesis

noncomputable section

open Real

theorem sphaleron_conversion (Q L u d e H : ℝ) (h1 : 3 * Q + L = 0) (h2 : u = Q + H) (h3 : d = Q - H)
    (h4 : e = L - H) (h5 : 3 * (Q + 2 * u - d - L - e) + 2 * H = 0) :
    79 * (3 * (2 * Q + u + d)) = 28 * (3 * (2 * Q + u + d) - 3 * (2 * L + e)) := by
  subst h2 h3 h4
  have hL : L = -(3 * Q) := by linarith
  subst hL
  linarith

theorem conversion_example : (28 : ℚ) - (-51) = 79 ∧ (0 : ℚ) - (-79) = 79 := by
  constructor <;> norm_num

/-- c₁ = a + bi, c₂ = p + qi, I = x + yi; Im(c̄₁c₂) = aq − bp -/
theorem cp_interference (a b p q x y : ℝ) :
    ((a + (p * x - q * y)) ^ 2 + (b + (p * y + q * x)) ^ 2)
      - ((a + (p * x + q * y)) ^ 2 + (-b + (p * y - q * x)) ^ 2) = -4 * (a * q - b * p) * y := by ring

theorem cp_example : (0.95 : ℝ) ^ 2 + 0.05 ^ 2 = 0.905 ∧ (1.05 : ℝ) ^ 2 + 0.05 ^ 2 = 1.105 ∧
    (0.905 : ℝ) - 1.105 = -4 * 0.1 * 0.5 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

theorem seesaw : (5.0e-2 : ℝ) < 174 ^ 2 / 6e14 * 1e9 ∧ (174 : ℝ) ^ 2 / 6e14 * 1e9 < 5.1e-2 := by
  constructor <;> norm_num

def epsMax (M : ℝ) : ℝ := 3 / (16 * π) * (M * 5e-11 / 174 ^ 2)

theorem davidson_ibarra : (9.8e-7 : ℝ) < epsMax 1e10 ∧ epsMax 1e10 < 9.9e-7 := by
  unfold epsMax
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have p : (0 : ℝ) < 16 * π := by positivity
  rw [div_mul_eq_mul_div]
  constructor
  · rw [lt_div_iff₀ p]; norm_num; linarith
  · rw [div_lt_iff₀ p]; norm_num; linarith

theorem equilibrium_mass :
    (1.06e-3 : ℝ) < 8 * π * 174 ^ 2 * 1.66 * Real.sqrt 106.75 / 1.2209e19 * 1e9 ∧
      8 * π * 174 ^ 2 * 1.66 * Real.sqrt 106.75 / 1.2209e19 * 1e9 < 1.08e-3 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have s1 : (10.33 : ℝ) < Real.sqrt 106.75 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have s2 : Real.sqrt 106.75 < 10.34 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have e : 8 * π * 174 ^ 2 * 1.66 * Real.sqrt 106.75 / 1.2209e19 * 1e9
      = (π * Real.sqrt 106.75) * (8 * 174 ^ 2 * 1.66 / 1.2209e19 * 1e9) := by ring
  have l : (3.1415 : ℝ) * 10.33 < π * Real.sqrt 106.75 := by nlinarith
  have u : π * Real.sqrt 106.75 < (3.1416 : ℝ) * 10.34 := by nlinarith
  rw [e]
  constructor
  · refine lt_trans ?_ (mul_lt_mul_of_pos_right l (by norm_num)); norm_num
  · refine lt_trans (mul_lt_mul_of_pos_right u (by norm_num)) ?_; norm_num

/-- measured baryon density parameter Ω_b h² -/
axiom omb : ℝ
/-- Planck 2018: 0.02237 ± 0.00015 -/
axiom omb_bar : |omb - 0.02237| ≤ 0.00015

/-- n_B/s from Ω_b h² -/
def YB : ℝ := 2.739e-8 * omb / 7.04
/-- the product ε·κ needed for Y_B = (28/79)·3.90e-3·ε·κ -/
def need : ℝ := YB / (28 / 79 * 3.90e-3)

theorem required_product : (6.2e-8 : ℝ) < need ∧ need < 6.4e-8 := by
  have h := abs_le.mp omb_bar
  have e : need = omb * (2.739e-8 / 7.04 / (28 / 79 * 3.90e-3)) := by unfold need YB; ring
  have l : (0.02222 : ℝ) ≤ omb := by linarith [h.1]
  have u : omb ≤ (0.02252 : ℝ) := by linarith [h.2]
  rw [e]
  constructor
  · refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right l (by norm_num)); norm_num
  · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right u (by norm_num)) ?_; norm_num

theorem mass_bound_order (M : ℝ) (hM : M ≤ 6e8) : epsMax M < need := by
  have hn := required_product.1
  have h1 := Real.pi_gt_d4
  have p : (0 : ℝ) < 16 * π := by positivity
  refine lt_trans ?_ hn
  unfold epsMax
  rw [div_mul_eq_mul_div, div_lt_iff₀ p]
  have : M * 5e-11 / 174 ^ 2 ≤ 6e8 * 5e-11 / 174 ^ 2 := by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact mul_le_mul_of_nonneg_right hM (by norm_num)
  norm_num at this ⊢
  linarith

end

end WikiPhysics.Leptogenesis
