import WikiPhysics.Basic

/-!
# Pontecorvo–Maki–Nakagawa–Sakata matrix — מטריצת PMNS

Checks of the algebra and worked numbers in the article.

* `dirac_count`, `angles_plus_phases`: an n×n unitary matrix has n² real parameters; rephasing the 2n
  fields removes 2n − 1 of them, leaving (n − 1)², which splits into n(n − 1)/2 angles and
  (n − 1)(n − 2)/2 phases. `count_three`: for n = 3 that is 3 angles + 1 phase; `count_two`: for n = 2,
  1 angle and no phase. `majorana_extra`: Majorana fields add n(n − 1)/2 − (n − 1)(n − 2)/2 = n − 1
  phases (2 for n = 3).
* `row_e_norm`, `col_3_norm`, `row_mu_norm`: in the standard parametrisation the e-row, the third
  column and the μ-row (with the CP phase δ, entering only through cos δ) have unit norm whenever
  cᵢⱼ² + sᵢⱼ² = 1. These are algebraic identities in the real variables cᵢⱼ, sᵢⱼ, cos δ.
* `tbm_doubly_stochastic`: the squared moduli of the tribimaximal matrix
  (2/3, 1/3, 0; 1/6, 1/3, 1/2; 1/6, 1/3, 1/2) have all rows and columns summing to 1.
* `osc_constant`: 10⁻⁶ eV·m / (4ħc), the constant in Δ = 1.267 Δm²[eV²] L[km] / E[GeV], is
  1.2668–1.2670 (exact SI h, c, e; π bounds).
* `sin2_2theta13`: 4 s²(1 − s²) for s² = sin²θ₁₃ = 0.02205 is 0.0862–0.0863;
  `daya_bay_survival`: with sin²Δ₃₁ = 0.9318 (an input) the survival probability is 0.919–0.920.
* `jmax_bounds`: J_max = c₁₂s₁₂c₂₃s₂₃c₁₃²s₁₃ for s₁₂² = 0.3032, s₂₃² = 0.5713, s₁₃² = 0.02205 is
  0.0330–0.0331 (proved through J_max²).
* `m2_bounds`, `m3_bounds`: √(7.41e-5 eV²) is 8.60–8.62 meV and √(2.507e-3 eV²) is 50.0–50.2 meV.
* **Experimental axiom** `dayabay_sin2_2t13`: Daya Bay final result sin²2θ₁₃ = 0.0851 ± 0.0024
  (published bar, quoted from memory). `tbm_outside_error_bar`: the tribimaximal ansatz (θ₁₃ = 0,
  i.e. sin²2θ₁₃ = 0) lies outside it. `nufit_within_error_bar`: the global-fit value 0.0862–0.0863
  lies inside (a consistency check: the global fit includes Daya Bay).
-/

namespace WikiPhysics.PMNSMatrix

noncomputable section

open WikiPhysics

theorem dirac_count (n : ℝ) : n ^ 2 - (2 * n - 1) = (n - 1) ^ 2 := by ring

theorem angles_plus_phases (n : ℝ) :
    n * (n - 1) / 2 + (n - 1) * (n - 2) / 2 = (n - 1) ^ 2 := by ring

theorem count_three : (3 : ℝ) * (3 - 1) / 2 = 3 ∧ ((3 : ℝ) - 1) * (3 - 2) / 2 = 1 := by
  constructor <;> norm_num

theorem count_two : (2 : ℝ) * (2 - 1) / 2 = 1 ∧ ((2 : ℝ) - 1) * (2 - 2) / 2 = 0 := by
  constructor <;> norm_num

theorem majorana_extra (n : ℝ) : n * (n - 1) / 2 - (n - 1) * (n - 2) / 2 = n - 1 := by ring

theorem row_e_norm (c12 s12 c13 s13 : ℝ) (h12 : c12 ^ 2 + s12 ^ 2 = 1) (h13 : c13 ^ 2 + s13 ^ 2 = 1) :
    (c12 * c13) ^ 2 + (s12 * c13) ^ 2 + s13 ^ 2 = 1 := by
  linear_combination c13 ^ 2 * h12 + h13

theorem col_3_norm (c13 s13 c23 s23 : ℝ) (h13 : c13 ^ 2 + s13 ^ 2 = 1) (h23 : c23 ^ 2 + s23 ^ 2 = 1) :
    s13 ^ 2 + (s23 * c13) ^ 2 + (c23 * c13) ^ 2 = 1 := by
  linear_combination c13 ^ 2 * h23 + h13

/-- |a + b e^{iδ}|² = a² + b² + 2ab cos δ for real a, b; the μ-row has unit norm for every δ. -/
theorem row_mu_norm (c12 s12 c13 s13 c23 s23 cd : ℝ) (h12 : c12 ^ 2 + s12 ^ 2 = 1)
    (h13 : c13 ^ 2 + s13 ^ 2 = 1) (h23 : c23 ^ 2 + s23 ^ 2 = 1) :
    ((s12 * c23) ^ 2 + (c12 * s23 * s13) ^ 2 + 2 * (s12 * c23) * (c12 * s23 * s13) * cd) +
    ((c12 * c23) ^ 2 + (s12 * s23 * s13) ^ 2 - 2 * (c12 * c23) * (s12 * s23 * s13) * cd) +
    (s23 * c13) ^ 2 = 1 := by
  linear_combination (c23 ^ 2 + s23 ^ 2 * s13 ^ 2) * h12 + s23 ^ 2 * h13 + h23

theorem tbm_doubly_stochastic :
    (2 / 3 + 1 / 3 + 0 : ℝ) = 1 ∧ (1 / 6 + 1 / 3 + 1 / 2 : ℝ) = 1 ∧
    (2 / 3 + 1 / 6 + 1 / 6 : ℝ) = 1 ∧ (1 / 3 + 1 / 3 + 1 / 3 : ℝ) = 1 ∧
    (0 + 1 / 2 + 1 / 2 : ℝ) = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-- ħc in eV·m. -/
def hbarc : ℝ := h * c / (2 * Real.pi * e)

theorem osc_constant : (1.2668 : ℝ) < 1e-6 / (4 * hbarc) ∧ 1e-6 / (4 * hbarc) < 1.2670 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have hp := Real.pi_pos
  have e1 : (1e-6 : ℝ) / (4 * hbarc) = Real.pi * (2e-6 * e / (4 * h * c)) := by
    unfold hbarc h c e; first | (field_simp; ring) | field_simp
  rw [e1]
  unfold h c e
  constructor <;> nlinarith

def s13sq : ℝ := 0.02205

theorem sin2_2theta13 : (0.0862 : ℝ) < 4 * s13sq * (1 - s13sq) ∧ 4 * s13sq * (1 - s13sq) < 0.0863 := by
  unfold s13sq; constructor <;> norm_num

theorem daya_bay_survival :
    (0.919 : ℝ) < 1 - 4 * s13sq * (1 - s13sq) * 0.9318 ∧ 1 - 4 * s13sq * (1 - s13sq) * 0.9318 < 0.920 := by
  unfold s13sq; constructor <;> norm_num

def jmaxSq (a b q : ℝ) : ℝ := a * (1 - a) * (b * (1 - b)) * (1 - q) ^ 2 * q

theorem jmax_bounds : (0.0330 : ℝ) ^ 2 < jmaxSq 0.3032 0.5713 0.02205 ∧
    jmaxSq 0.3032 0.5713 0.02205 < (0.0331 : ℝ) ^ 2 := by
  unfold jmaxSq; constructor <;> norm_num

theorem m2_bounds : (8.60e-3 : ℝ) < Real.sqrt 7.41e-5 ∧ Real.sqrt 7.41e-5 < 8.62e-3 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem m3_bounds : (50.0e-3 : ℝ) < Real.sqrt 2.507e-3 ∧ Real.sqrt 2.507e-3 < 50.2e-3 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- Daya Bay final: sin²2θ₁₃ = 0.0851 ± 0.0024 (published bar, from memory). -/
axiom dayabay_sin2_2t13 : ℝ
axiom dayabay_sin2_2t13_bar : (pm 0.0851 0.0024).mem dayabay_sin2_2t13

/-- Tribimaximal mixing predicts θ₁₃ = 0, hence sin²2θ₁₃ = 4·0·(1 − 0) = 0: excluded. -/
theorem tbm_outside_error_bar : ¬ (pm 0.0851 0.0024).mem (4 * 0 * (1 - 0)) := by
  unfold pm Bar.mem; norm_num

theorem nufit_within_error_bar : (pm 0.0851 0.0024).mem (4 * s13sq * (1 - s13sq)) := by
  have h := sin2_2theta13
  unfold pm Bar.mem
  constructor <;> linarith [h.1, h.2]

end

end WikiPhysics.PMNSMatrix
