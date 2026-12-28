import WikiPhysics.Basic

/-!
# Freezing-point depression (ירידת נקודת קיפאון)

* `equilibrium`: `0 = ΔH (1 − T/T₀) + R T ln x` is equivalent to `ln x = −(ΔH/R)(1/T − 1/T₀)` (one direction, solved for `ln x`);
* `lowers`: a solvent fraction below 1 gives `T < T₀`;
* `osmotic`: 12.2 bar per kelvin; `molar_mass`, `milk`: worked numbers.

Data (axioms): `Kf`, the tabulated cryoscopic constant of water 1.86 K kg/mol, bar ± 0.005 (**ours**, half a unit of the last digit);
`eut`, the eutectic of NaCl–water, 21.1 K below zero at 5.17 mol/kg (water.lsbu.ac.uk), bar ± 0.1 (**ours**).
`cryoscopic_within_error_bar`: `R T₀² M/ΔH` with ΔH = 6009.5 J/mol lies in the bar;
`linear_law_outside_error_bar`: the linear law gives 19.2 K at the eutectic composition, outside the bar.

Not checked: the logarithmic law at the eutectic (computed numerically), the hydration model.
-/

namespace WikiPhysics.FreezingPointDepression

noncomputable section

open Real

theorem equilibrium (H Rg T T0 x : ℝ) (hR : Rg ≠ 0) (hT : T ≠ 0) (h0 : T0 ≠ 0)
    (h : H * (1 - T / T0) + Rg * T * log x = 0) : log x = -(H / Rg) * (1 / T - 1 / T0) := by
  have h1 : Rg * T * log x = -(H * (1 - T / T0)) := by linarith
  have h2 : log x = -(H * (1 - T / T0)) / (Rg * T) := by
    rw [eq_div_iff (mul_ne_zero hR hT)]; linarith
  rw [h2]
  field_simp

theorem lowers (H Rg T T0 x : ℝ) (hH : 0 < H) (hR : 0 < Rg) (hT : 0 < T) (h0 : 0 < T0)
    (hx0 : 0 < x) (hx : x < 1) (h : H * (1 - T / T0) + Rg * T * log x = 0) : T < T0 := by
  have l : log x < 0 := Real.log_neg hx0 hx
  have p : Rg * T * log x < 0 := mul_neg_of_pos_of_neg (mul_pos hR hT) l
  have q : 0 < H * (1 - T / T0) := by linarith
  have r : 0 < 1 - T / T0 := by
    by_contra hc
    push_neg at hc
    have w := mul_le_mul_of_nonneg_left hc hH.le
    rw [mul_zero] at w
    linarith
  have s : T / T0 < 1 := by linarith
  exact (div_lt_one h0).mp s

/-- `R T₀² M / ΔH` -/
def KfTheory : ℝ := 8.314462618 * 273.15 ^ 2 * 0.0180153 / 6009.5

axiom Kf : ℝ
axiom Kf_bar : (pm 1.86 0.005).mem Kf

theorem cryoscopic_within_error_bar : (pm 1.86 0.005).mem KfTheory := by
  constructor
  · show (1.86 : ℝ) - 0.005 ≤ KfTheory
    unfold KfTheory; norm_num
  · show KfTheory ≤ (1.86 : ℝ) + 0.005
    unfold KfTheory; norm_num

axiom eut : ℝ
axiom eut_bar : (pm 21.1 0.1).mem eut

theorem linear_law_outside_error_bar : 1.86 * (2 * 5.17) < eut := by
  have h : (21.1 : ℝ) - 0.1 ≤ eut := eut_bar.1
  norm_num at h ⊢
  linarith

/-- Pa per kelvin -/
theorem osmotic : (12.2e5 : ℝ) < 6009.5 / (273.15 * 1.802e-5) ∧ (6009.5 / (273.15 * 1.802e-5) : ℝ) < 12.3e5 := by
  constructor <;> norm_num

theorem ebullioscopic : (0.512 : ℝ) < 8.314462618 * 373.15 ^ 2 * 0.0180153 / 40660 ∧
    (8.314462618 * 373.15 ^ 2 * 0.0180153 / 40660 : ℝ) < 0.514 := by constructor <;> norm_num

theorem molar_mass : (1.00 / (0.80 / 5.12 * 0.050) : ℝ) = 128 := by norm_num

theorem milk : (0.90 : ℝ) < 0.47 / 0.52 ∧ (0.52 / 0.47 - 1 : ℝ) < 0.11 := by constructor <;> norm_num

end

end WikiPhysics.FreezingPointDepression
