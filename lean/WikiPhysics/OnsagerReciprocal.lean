import WikiPhysics.Basic

/-!
# Onsager reciprocal relations (יחסי ההדדיות של אונסאגר)

The general relation is **not** proved (it needs the regression hypothesis). Checked here:
* `kelvin`: `L₁₂ = L₂₁` gives `Π = T S`;
* `second_law_bound`: a non-negative entropy production bounds the coupling, `L₁₂² ≤ L₁₁ L₂₂`;
* `saxen`: streaming potential and electro-osmosis have the same ratio;
* `last_step`: equal two-time correlations give a symmetric matrix;
* `detailed_balance_symm`, `cycle_not_symm`: the three-state example.

Data (axioms), with the errors printed in D. G. Miller's report (OSTI 4220969; Chem. Rev. 60, 15, 1960):
* `ratioQ`, the ratio `L₁₂/L₂₁` for quartz powder in acetone, 0.96 ± 0.08;
* `dSalt`, the difference of the two sides of the diffusion test for NaCl(0.5)–KCl(0.5), 1.76 − 1.80 ± 0.05 (probable error);
* `dRaf`, the same for the first raffinose–KCl experiment, 1.55 − 1.16 ± 0.21.
`quartz_within_error_bar`, `salt_within_error_bar`: reciprocity (1, resp. 0) lies in the bar;
`raffinose_outside_error_bar`: in the first raffinose experiment it does not (a repeated one agreed).
-/

namespace WikiPhysics.OnsagerReciprocal

noncomputable section

/-- Peltier: heat per charge at uniform temperature -/
def peltier (L11 L21 : ℝ) : ℝ := L21 / L11
/-- Seebeck: field per temperature gradient at zero current -/
def seebeck (L11 L12 T : ℝ) : ℝ := L12 / (T * L11)

theorem zero_current (L11 L12 T g : ℝ) (h : L11 ≠ 0) (hT : T ≠ 0) :
    L11 * ((seebeck L11 L12 T * g) / T) + L12 * (-(g / T ^ 2)) = 0 := by
  unfold seebeck
  field_simp
  try ring

theorem kelvin (L11 L12 L21 T : ℝ) (hT : T ≠ 0) (h : L12 = L21) : peltier L11 L21 = T * seebeck L11 L12 T := by
  unfold peltier seebeck
  rw [h, mul_div_assoc', mul_div_mul_left _ _ hT]

theorem copper_constantan : (293 * 40e-6 : ℝ) = 0.01172 := by norm_num

theorem second_law_bound (a b c : ℝ) (ha : 0 < a) (h : ∀ x y : ℝ, 0 ≤ a * x ^ 2 + 2 * b * x * y + c * y ^ 2) :
    b ^ 2 ≤ a * c := by
  have h1 := h (-b) a
  have h2 : 0 ≤ a * (a * c - b ^ 2) := by nlinarith
  have h3 : 0 ≤ a * c - b ^ 2 := nonneg_of_mul_nonneg_right h2 ha
  linarith

/-- the figure of merit in terms of the coefficients, with `σ = L₁₁/T` and `κ = (L₂₂ − L₁₂²/L₁₁)/T²` -/
theorem figure_of_merit (a b c T : ℝ) (ha : a ≠ 0) (hT : T ≠ 0) (hd : a * c - b ^ 2 ≠ 0) :
    seebeck a b T ^ 2 * (a / T) * T * (a * c - b ^ 2) = b ^ 2 * ((c - b ^ 2 / a) / T ^ 2) := by
  unfold seebeck
  field_simp
  try ring

theorem generator : (0.082 : ℝ) < 0.4 * (1.4142 - 1) / (1.4142 + 0.6) ∧
    (0.4 * (1.4142 - 1) / (1.4142 + 0.6) : ℝ) < 0.083 := by
  constructor <;> norm_num

theorem saxen (L12 L21 L22 p V : ℝ) (h22 : L22 ≠ 0) (hp : p ≠ 0) (h : L12 = L21)
    (open_circuit : L21 * p + L22 * V = 0) : V / p = -(L12 / L22) := by
  rw [h, div_eq_iff hp]
  have : V = -(L21 * p) / L22 := by rw [eq_div_iff h22]; linarith
  rw [this]; ring

theorem last_step (C k τ Lij Lji : ℝ) (hk : k ≠ 0) (hτ : τ ≠ 0)
    (h : C - τ * k * Lji = C - τ * k * Lij) : Lij = Lji := by
  have h1 : τ * k * Lji = τ * k * Lij := by linarith
  exact (mul_left_cancel₀ (mul_ne_zero hτ hk) h1).symm

/-- with exchange numbers `w` (per second) in both directions the response matrix is symmetric -/
def Lbal (wAB wBC wCA : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![wAB + wCA, -wAB, -wCA; -wAB, wAB + wBC, -wBC; -wCA, -wBC, wBC + wCA]

theorem detailed_balance_symm (a b c : ℝ) : (Lbal a b c).transpose = Lbal a b c := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Lbal, Matrix.transpose_apply]

/-- one-way cycle A → B → C → A -/
def Lcyc (w : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![w, 0, -w; -w, w, 0; 0, -w, w]

theorem cycle_not_symm : (Lcyc 20).transpose ≠ Lcyc 20 := by
  intro h
  have := congrFun (congrFun h 0) 1
  simp [Lcyc, Matrix.transpose_apply] at this

/-! ## Experiments -/

axiom ratioQ : ℝ
axiom ratioQ_bar : (pm 0.96 0.08).mem ratioQ

theorem quartz_within_error_bar : (pm 0.96 0.08).mem 1 := by
  constructor
  · show (0.96 : ℝ) - 0.08 ≤ 1
    norm_num
  · show (1 : ℝ) ≤ 0.96 + 0.08
    norm_num

axiom dSalt : ℝ
axiom dSalt_bar : (pm (1.76 - 1.80) 0.05).mem dSalt

theorem salt_within_error_bar : (pm (1.76 - 1.80) 0.05).mem 0 := by
  constructor
  · show (1.76 - 1.80 : ℝ) - 0.05 ≤ 0
    norm_num
  · show (0 : ℝ) ≤ (1.76 - 1.80) + 0.05
    norm_num

axiom dRaf : ℝ
axiom dRaf_bar : (pm (1.55 - 1.16) 0.21).mem dRaf

theorem raffinose_outside_error_bar : dRaf ≠ 0 := by
  have h : (1.55 - 1.16 : ℝ) - 0.21 ≤ dRaf := dRaf_bar.1
  norm_num at h
  intro h0
  rw [h0] at h
  norm_num at h

end

end WikiPhysics.OnsagerReciprocal
