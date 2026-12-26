import WikiPhysics.Basic

/-!
# Heat of vaporization (חום האידוי)

* **Experimental axioms** (all bars are **ours**, comfortable margins around tabulated values
  recalled from memory; not published uncertainties):
  * `ΔH_vap` of water at 100 °C: `40.66 ± 0.02 kJ/mol`;
  * `ΔH_vap` of water at 25 °C: `43.99 ± 0.02 kJ/mol`;
  * boiling point of water at 2 atm (202.65 kPa): `393.7 ± 0.4 K` (about 120.6 °C, interpolated
    in steam tables).
* **Theory and checks.**
  * Unit conversions: `40.66/0.018015 ∈ (2256.9, 2257.1)` kJ/kg; `40660/96485.33 ∈
    (0.4214, 0.4215)` eV per molecule, and `k_B · 373.15 K / e ∈ (0.03215, 0.03216)` eV.
  * `ΔH = ΔU + pΔv`: `pΔv M = 101325 × (1.6720 - 0.0010435) × 0.018015 ∈ (3050, 3051)` J/mol,
    `RT ∈ (3102.5, 3102.6)` J/mol, `ΔU ∈ (37609, 37610)` J/mol.
  * Kirchhoff with constant `ΔC_p = -41.7 J/(mol K)` from 100 °C to 25 °C: the prediction is
    below the 25 °C value by between 0.16 and 0.25 kJ/mol (`kirchhoff_low`), i.e. by less than
    1 % (`kirchhoff_within_one_percent`). This is a model-error statement, not an agreement
    within the bar.
  * Integrated Clausius–Clapeyron, `1/T₂ = 1/T₁ - R ln 2/ΔH` with `ΔH = 40.66 kJ/mol`:
    `T₂ ∈ (393.9, 394.1)` K (`pressure_cooker_bounds`, using the bounds on `ln 2`), inside the
    2-atm bar (`pressure_cooker_within_error_bar`).
  * Slope `dT/dp = RT²/(pΔH) ∈ (0.280, 0.282)` K/kPa; Trouton ratios for water, benzene and
    nitrogen; the sweating (9.88 K) and rainfall (79 W/m²) estimates.
* **Not checked.** The Watson correlation (needs real powers), the 90–100 °C secant estimate
  41.48 kJ/mol and its compressibility correction (need `ln 1.445`), and the hydrogen-bond
  estimate.
-/

namespace WikiPhysics.HeatOfVaporization
open WikiPhysics

noncomputable section

/-! ## Units -/

theorem per_kg : (2256.9 : ℝ) < 40.66 / 0.018015 ∧ (40.66 / 0.018015 : ℝ) < 2257.1 := by
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

theorem per_molecule_eV : (0.4214 : ℝ) < 40660 / 96485.33 ∧ (40660 / 96485.33 : ℝ) < 0.4215 := by
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

theorem kT_eV : (0.03215 : ℝ) < kB * 373.15 / e ∧ kB * 373.15 / e < 0.03216 := by
  unfold kB e
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

/-! ## Energy and work -/

def pdv : ℝ := 101325 * (1.6720 - 0.0010435) * 0.018015

theorem pdv_bounds : (3050 : ℝ) < pdv ∧ pdv < 3051 := by
  unfold pdv; constructor <;> norm_num

theorem RT_bounds : (3102.5 : ℝ) < R * 373.15 ∧ R * 373.15 < 3102.6 := by
  unfold R kB NA; constructor <;> norm_num

theorem dU_bounds : (37609 : ℝ) < 40660 - pdv ∧ 40660 - pdv < 37610 := by
  obtain ⟨a, b⟩ := pdv_bounds
  constructor <;> linarith

theorem work_fraction : pdv / 40660 < 0.076 := by
  obtain ⟨a, b⟩ := pdv_bounds
  rw [div_lt_iff₀ (by norm_num)]; linarith

/-! ## Kirchhoff's law -/

/-- `ΔH_vap` of water at 100 °C, kJ/mol. -/
axiom dH100 : ℝ
/-- 40.66 with **our** bar ±0.02. -/
axiom dH100_bar : (pm 40.66 0.02).mem dH100
/-- `ΔH_vap` of water at 25 °C, kJ/mol. -/
axiom dH25 : ℝ
/-- 43.99 with **our** bar ±0.02. -/
axiom dH25_bar : (pm 43.99 0.02).mem dH25

/-- Kirchhoff with constant `ΔC_p = -41.7 J/(mol K) = -0.0417 kJ/(mol K)`. -/
def kirchhoff (H T1 T2 : ℝ) : ℝ := H + (-0.0417) * (T2 - T1)

theorem kirchhoff_low :
    (0.16 : ℝ) < dH25 - kirchhoff dH100 100 25 ∧ dH25 - kirchhoff dH100 100 25 < 0.25 := by
  obtain ⟨a1, a2⟩ := dH100_bar
  obtain ⟨b1, b2⟩ := dH25_bar
  simp only [pm] at a1 a2 b1 b2
  unfold kirchhoff
  constructor <;> linarith

theorem kirchhoff_within_one_percent :
    |dH25 - kirchhoff dH100 100 25| < 0.01 * dH25 := by
  obtain ⟨k1, k2⟩ := kirchhoff_low
  obtain ⟨b1, b2⟩ := dH25_bar
  simp only [pm] at b1 b2
  rw [abs_lt]; constructor <;> linarith

/-! ## Pressure cooker: integrated Clausius–Clapeyron -/

/-- `1/T₂ = 1/T₁ - R ln(p₂/p₁)/ΔH`, with `p₂/p₁ = 2`, `ΔH = 40660 J/mol`. -/
def invT2 : ℝ := 1 / 373.15 - R * Real.log 2 / 40660

theorem invT2_bounds : (0.0025378 : ℝ) < invT2 ∧ invT2 < 0.0025385 := by
  have a := Real.log_two_gt_d9
  have b := Real.log_two_lt_d9
  unfold invT2 R kB NA
  constructor <;> nlinarith

theorem pressure_cooker_bounds : (393.9 : ℝ) < 1 / invT2 ∧ 1 / invT2 < 394.1 := by
  obtain ⟨a, b⟩ := invT2_bounds
  have hp : 0 < invT2 := by linarith
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

/-- Boiling point of water at 202.65 kPa, K. -/
axiom T2atm : ℝ
/-- About 393.7 K (120.6 °C), with **our** bar ±0.4 K. -/
axiom T2atm_bar : (pm 393.7 0.4).mem T2atm

theorem pressure_cooker_within_error_bar : (pm 393.7 0.4).mem (1 / invT2) := by
  obtain ⟨a, b⟩ := pressure_cooker_bounds
  show (393.7 : ℝ) - 0.4 ≤ 1 / invT2 ∧ 1 / invT2 ≤ 393.7 + 0.4
  constructor <;> linarith

theorem pressure_cooker_close : |1 / invT2 - T2atm| ≤ 0.8 := by
  obtain ⟨a, b⟩ := pressure_cooker_bounds
  obtain ⟨m1, m2⟩ := T2atm_bar
  simp only [pm] at m1 m2
  rw [abs_le]; constructor <;> linarith

/-- Boiling-point slope near 100 °C, K/kPa: `R T² / (p ΔH) × 1000`. -/
theorem slope_bounds :
    (0.280 : ℝ) < R * 373.15 ^ 2 / (101325 * 40660) * 1000 ∧
    R * 373.15 ^ 2 / (101325 * 40660) * 1000 < 0.282 := by
  unfold R kB NA
  constructor <;> norm_num

/-! ## Trouton ratios and everyday estimates -/

theorem trouton_water : (108.9 : ℝ) < 40660 / 373.15 ∧ (40660 / 373.15 : ℝ) < 109.0 := by
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

theorem trouton_benzene : (86.9 : ℝ) < 30720 / 353.24 ∧ (30720 / 353.24 : ℝ) < 87.0 := by
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

theorem trouton_nitrogen : (71.9 : ℝ) < 5570 / 77.36 ∧ (5570 / 77.36 : ℝ) < 72.1 := by
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

theorem sweat_heating : (9.8 : ℝ) < 2.42e6 / (70 * 3500) ∧ (2.42e6 / (70 * 3500) : ℝ) < 9.9 := by
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

theorem rain_flux : (79 : ℝ) < 2.5e9 / 3.156e7 ∧ (2.5e9 / 3.156e7 : ℝ) < 80 := by
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

end

end WikiPhysics.HeatOfVaporization
