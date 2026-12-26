import WikiPhysics.Basic

/-!
# Fourier's law (חוק פורייה)

Checks of the worked examples of the article. Material constants are rounded textbook
values (our inputs).

* **Series resistances**: single glazing `0.13 + 0.004 + 0.04 = 0.174 m²K/W`, so 20 K drive
  between 114 and 115 W per m²; composite wall `0.2/0.7 + 0.05/0.04 = 1.5357…`.
* **Cylindrical shell** `Q/L = 2πkΔT / ln(r₂/r₁)` with `k = 0.05`, `ΔT = 130 K`, `r₂/r₁ = 2`:
  between 58 and 60 W/m.
* **Critical radius of insulation** `r_c = k/h`: the derivative `1/(2πkr) − 1/(2πhr²)` of the
  total resistance `ln(r/r₁)/(2πk) + 1/(2πrh)` (differentiated by hand, not in Lean) vanishes
  at `r = k/h` (symbolic); `0.05/10 = 5 mm`.

**Experimental axiom**: the Lorenz number of silver at 0 °C, `2.31 × 10⁻⁸ W Ω K⁻²`, with a bar
`± 0.02 × 10⁻⁸` that is *ours* (value quoted from memory of Kittel's table). The Sommerfeld
value `L₀ = (π²/3)(k_B/e)²` (exact SI constants) is between 2.44 and 2.45 × 10⁻⁸; we prove it is
within 7 % of the measured value but **outside** its bar (`sommerfeld_outside_error_bar`):
inelastic scattering makes real metals deviate from the Wiedemann–Franz law.
-/

namespace WikiPhysics.FourierLaw

open WikiPhysics Real

theorem glazing : (0.13 : ℝ) + 0.004 + 0.04 = 0.174 ∧ 114 < (20 : ℝ) / 0.174 ∧ (20 : ℝ) / 0.174 < 115 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

theorem composite_wall : 1.535 < (0.2 : ℝ) / 0.7 + 0.05 / 0.04 ∧ (0.2 : ℝ) / 0.7 + 0.05 / 0.04 < 1.536 := by
  constructor <;> norm_num

noncomputable def pipeLoss : ℝ := 2 * π * 0.05 * 130 / Real.log 2

theorem pipeLoss_bounds : 58 < pipeLoss ∧ pipeLoss < 60 := by
  have p1 := pi_gt_d4; have p2 := pi_lt_d4
  have l1 := Real.log_two_gt_d9; have l2 := Real.log_two_lt_d9
  have hl : 0 < Real.log 2 := by linarith
  unfold pipeLoss
  constructor
  · rw [lt_div_iff₀ hl]; nlinarith
  · rw [div_lt_iff₀ hl]; nlinarith

/-- The derivative of the total resistance per unit length of an insulated pipe,
`ln(r/r₁)/(2πk) + 1/(2πrh)`, is `1/(2πkr) − 1/(2πhr²)`; it vanishes at `r = k/h`. -/
theorem critical_radius (k h : ℝ) (hk : 0 < k) (hh : 0 < h) :
    1 / (2 * π * k * (k / h)) - 1 / (2 * π * h * (k / h) ^ 2) = 0 := by
  have hp : 0 < π := pi_pos
  have hk' : k ≠ 0 := ne_of_gt hk
  have hh' : h ≠ 0 := ne_of_gt hh
  first | (field_simp; ring) | field_simp

theorem critical_radius_example : (0.05 : ℝ) / 10 = 0.005 := by norm_num

/-! ## Wiedemann–Franz -/

noncomputable def L0 : ℝ := π ^ 2 / 3 * (kB / e) ^ 2

theorem L0_bounds : 2.44e-8 < L0 ∧ L0 < 2.45e-8 := by
  have p1 := pi_gt_d4; have p2 := pi_lt_d4
  have hsq1 : 3.1415 ^ 2 < π ^ 2 := by nlinarith
  have hsq2 : π ^ 2 < 3.1416 ^ 2 := by nlinarith
  have hk : L0 = π ^ 2 * ((1.380649e-23 / 1.602176634e-19) ^ 2 / 3) := by
    unfold L0 kB e; ring
  have c1 : (2.4752e-9 : ℝ) < (1.380649e-23 / 1.602176634e-19) ^ 2 / 3 := by norm_num
  have c2 : (1.380649e-23 / 1.602176634e-19 : ℝ) ^ 2 / 3 < 2.4753e-9 := by norm_num
  rw [hk]
  generalize ((1.380649e-23 / 1.602176634e-19 : ℝ) ^ 2 / 3) = K at c1 c2 ⊢
  constructor <;> nlinarith

axiom lorenzAg : ℝ
/-- `2.31 ± 0.02 × 10⁻⁸` (our bar). -/
axiom lorenzAg_bar : (pm 2.31e-8 0.02e-8).mem lorenzAg

theorem sommerfeld_within_seven_percent : |L0 - lorenzAg| < 0.07 * lorenzAg := by
  obtain ⟨a1, a2⟩ := lorenzAg_bar
  obtain ⟨b1, b2⟩ := L0_bounds
  rw [abs_lt]; constructor <;> linarith

theorem sommerfeld_outside_error_bar : ¬ (pm 2.31e-8 0.02e-8).mem L0 := by
  obtain ⟨b1, b2⟩ := L0_bounds
  unfold pm Bar.mem; intro h; linarith [h.2]

end WikiPhysics.FourierLaw
