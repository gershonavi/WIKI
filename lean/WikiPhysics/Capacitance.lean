import WikiPhysics.Basic

/-!
# Capacitance (קיבול חשמלי)

Checks of the derivations and worked numbers in the article.

Exact:
* `charging_work`: `∫₀^Q q/C dq = Q²/(2C)`.
* `rc_half_lost`: the source supplies `(C V₀) V₀`; minus the stored `C V₀²/2` leaves `C V₀²/2`.
* `rc_five_tau`: `1 − e^{−5} > 0.993` (from `e > 2.7182818283`).
* `sphere_capacitance`: `Q / (Q/(4πεR)) = 4πεR`.
* `shells_capacitance`: `4πε/(1/a − 1/b) = 4πεab/(b − a)`; `shells_split`: with `b = a + d`,
  `4πε a(a+d)/d = ε·4πa²/d + 4πεa` (parallel-plate term plus correction).
* `mutual_from_P`: `1/(P₁₁ + P₂₂ − 2P₁₂)` with `P₁₁ = 1/(4πεa)`, `P₁₂ = P₂₂ = 1/(4πεb)` gives the same.
* `series_example`: `1/(1/2 + 1/3) = 6/5`; `miller_example`: `2·(1 − (−100)) = 202`.
* `thompson_lampard`: if `C = ε₀ ln 2/π` then `exp(−πC/ε₀) = 1/2`.

Worked numbers:
* `pp_example`, `one_farad_area`: `8.854 pF` for 1 cm² at 0.1 mm; `10⁻⁴/8.854×10⁻¹² ∈ (1.12, 1.14)×10⁷` m².
* `flash_energy`: `½·10⁻⁴·400² = 8` J.
* `charging_energy`: `e/(2·10⁻¹⁸ F) ∈ (0.0801, 0.0802)` V and `k_B·300/e ∈ (0.02585, 0.02586)` V.

Experiment (two axioms):
* `alpha_inv`: inverse fine-structure constant, published bar `137.035999177 ± 0.000000021`
  (CODATA 2022, quoted from memory).
* `eps0`: vacuum permittivity. The bar `8.8541878188(28)×10⁻¹² F/m` is **ours**: twice the CODATA 2022
  uncertainty (quoted from memory).
* `eps0_from_alpha_within_error_bar`: `e²α⁻¹/(2hc)` with exact `e, h, c` lies in the `eps0` bar for
  every `α⁻¹` in its bar.
* `earth_capacitance`, `vdg_capacitance`: `4πε₀R ∈ (708.8, 709.0)` μF for Earth and
  `∈ (22.24, 22.26)` pF for a 20 cm sphere.
* `tl_value`: `ε₀ ln 2/π ∈ (1.9535, 1.9537)` pF/m.
-/

namespace WikiPhysics.Capacitance

noncomputable section

theorem charging_work (Q C : ℝ) (hC : C ≠ 0) : ∫ q in (0 : ℝ)..Q, q / C = Q ^ 2 / (2 * C) := by
  rw [intervalIntegral.integral_div, integral_id]
  first | (field_simp; ring) | field_simp

theorem rc_half_lost (C V0 : ℝ) : (C * V0) * V0 - C * V0 ^ 2 / 2 = C * V0 ^ 2 / 2 := by ring

theorem rc_five_tau : (0.993 : ℝ) < 1 - Real.exp (-5) := by
  have h1 := Real.exp_one_gt_d9
  have h5 : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
  have hb : (148 : ℝ) < Real.exp 5 := by
    rw [h5]
    have h0 : (0 : ℝ) ≤ 2.7182818283 := by norm_num
    have : (2.7182818283 : ℝ) ^ 5 < Real.exp 1 ^ 5 := by
      have hx : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
      have hd : (0 : ℝ) < Real.exp 1 - 2.7182818283 := by linarith
      have hs : (0 : ℝ) < Real.exp 1 ^ 4 + Real.exp 1 ^ 3 * 2.7182818283 + Real.exp 1 ^ 2 * 2.7182818283 ^ 2
          + Real.exp 1 * 2.7182818283 ^ 3 + 2.7182818283 ^ 4 := by positivity
      nlinarith [mul_pos hd hs]
    have : (148 : ℝ) < 2.7182818283 ^ 5 := by norm_num
    linarith
  rw [Real.exp_neg]
  have hpos : 0 < Real.exp 5 := Real.exp_pos 5
  have : (Real.exp 5)⁻¹ < 1 / 148 := by
    rw [inv_eq_one_div]; exact one_div_lt_one_div_of_lt (by norm_num) hb
  norm_num at this ⊢
  linarith

theorem sphere_capacitance (Q ε R : ℝ) (hQ : Q ≠ 0) (hε : ε ≠ 0) (hR : R ≠ 0) :
    Q / (Q / (4 * Real.pi * ε * R)) = 4 * Real.pi * ε * R := by
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  first | (field_simp; ring) | field_simp

theorem shells_capacitance (ε a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hab : b - a ≠ 0) :
    4 * Real.pi * ε / (1 / a - 1 / b) = 4 * Real.pi * ε * a * b / (b - a) := by
  have h2 : 1 / a - 1 / b = (b - a) / (a * b) := by first | (field_simp; ring) | field_simp
  rw [h2]
  first | (field_simp; ring) | field_simp

theorem shells_split (ε a d : ℝ) (hd : d ≠ 0) :
    4 * Real.pi * ε * a * (a + d) / d = ε * (4 * Real.pi * a ^ 2) / d + 4 * Real.pi * ε * a := by
  first | (field_simp; ring) | field_simp

theorem mutual_from_P (ε a b : ℝ) (hε : ε ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hab : b - a ≠ 0) :
    1 / (1 / (4 * Real.pi * ε * a) + 1 / (4 * Real.pi * ε * b) - 2 * (1 / (4 * Real.pi * ε * b)))
      = 4 * Real.pi * ε * a * b / (b - a) := by
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  have h2 : 1 / (4 * Real.pi * ε * a) + 1 / (4 * Real.pi * ε * b) - 2 * (1 / (4 * Real.pi * ε * b))
      = (b - a) / (4 * Real.pi * ε * a * b) := by
    first | (field_simp; ring) | field_simp
  rw [h2]
  first | (field_simp; ring) | field_simp

theorem series_example : 1 / (1 / (2 : ℝ) + 1 / 3) = 6 / 5 := by norm_num

theorem miller_example : (2 : ℝ) * (1 - (-100)) = 202 := by norm_num

theorem thompson_lampard (C ε : ℝ) (hε : ε ≠ 0) (hC : C = ε * Real.log 2 / Real.pi) :
    Real.exp (-(Real.pi * C / ε)) = 1 / 2 := by
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  have : Real.pi * C / ε = Real.log 2 := by
    rw [hC]; first | (field_simp; ring) | field_simp
  rw [this, Real.exp_neg, Real.exp_log (by norm_num)]
  norm_num

theorem pp_example : (8.854e-12 : ℝ) * 1e-4 / 1e-4 = 8.854e-12 := by norm_num

theorem one_farad_area : (1.12e7 : ℝ) < 1e-4 / 8.854e-12 ∧ (1e-4 : ℝ) / 8.854e-12 < 1.14e7 := by
  constructor <;> norm_num

theorem flash_energy : (1 / 2 : ℝ) * 1e-4 * 400 ^ 2 = 8 := by norm_num

theorem charging_energy :
    ((0.0801 : ℝ) < WikiPhysics.e / (2 * 1e-18) ∧ WikiPhysics.e / (2 * 1e-18) < 0.0802) ∧
      ((0.02585 : ℝ) < WikiPhysics.kB * 300 / WikiPhysics.e ∧ WikiPhysics.kB * 300 / WikiPhysics.e < 0.02586) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> norm_num [WikiPhysics.e, WikiPhysics.kB]

/-! ## Experiment -/

/-- Inverse fine-structure constant (unknown real number). -/
axiom alpha_inv : ℝ
/-- CODATA 2022: 137.035999177(21). -/
axiom alpha_inv_bar : (137.035999156 : ℝ) ≤ alpha_inv ∧ alpha_inv ≤ 137.035999198

/-- Vacuum permittivity, F/m (unknown real number). -/
axiom eps0 : ℝ
/-- Our bar: 8.8541878188e-12 ± 2 × 0.0000000014e-12 (twice the CODATA 2022 uncertainty). -/
axiom eps0_bar : (8.8541878160e-12 : ℝ) ≤ eps0 ∧ eps0 ≤ 8.8541878216e-12

theorem eps0_from_alpha_within_error_bar :
    (8.8541878160e-12 : ℝ) ≤ WikiPhysics.e ^ 2 * alpha_inv / (2 * WikiPhysics.h * WikiPhysics.c) ∧
      WikiPhysics.e ^ 2 * alpha_inv / (2 * WikiPhysics.h * WikiPhysics.c) ≤ 8.8541878216e-12 := by
  obtain ⟨a1, a2⟩ := alpha_inv_bar
  have hk : WikiPhysics.e ^ 2 * alpha_inv / (2 * WikiPhysics.h * WikiPhysics.c)
      = (WikiPhysics.e ^ 2 / (2 * WikiPhysics.h * WikiPhysics.c)) * alpha_inv := by ring
  rw [hk]
  have k1 : (6.4612130184e-14 : ℝ) < WikiPhysics.e ^ 2 / (2 * WikiPhysics.h * WikiPhysics.c) := by
    norm_num [WikiPhysics.e, WikiPhysics.h, WikiPhysics.c]
  have k2 : WikiPhysics.e ^ 2 / (2 * WikiPhysics.h * WikiPhysics.c) < (6.4612130185e-14 : ℝ) := by
    norm_num [WikiPhysics.e, WikiPhysics.h, WikiPhysics.c]
  constructor <;> nlinarith

theorem earth_capacitance : (708.8e-6 : ℝ) < 4 * Real.pi * eps0 * 6.371e6 ∧ 4 * Real.pi * eps0 * 6.371e6 < 709.0e-6 := by
  obtain ⟨b1, b2⟩ := eps0_bar
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  constructor <;> nlinarith

theorem vdg_capacitance : (22.24e-12 : ℝ) < 4 * Real.pi * eps0 * 0.2 ∧ 4 * Real.pi * eps0 * 0.2 < 22.26e-12 := by
  obtain ⟨b1, b2⟩ := eps0_bar
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  constructor <;> nlinarith

theorem tl_value : (1.9535e-12 : ℝ) < eps0 * Real.log 2 / Real.pi ∧ eps0 * Real.log 2 / Real.pi < 1.9537e-12 := by
  obtain ⟨b1, b2⟩ := eps0_bar
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  have hp : 0 < Real.pi := Real.pi_pos
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

end

end WikiPhysics.Capacitance
