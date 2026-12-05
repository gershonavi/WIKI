import WikiPhysics.Basic

/-!
# Embodied energy

Checks for the Hebrew article "אנרגיה גלומה":

* EROEI: if producing a gross output `E` costs `E/R`, the energy invested per unit of net energy
  is `1/(R - 1)`; for `R = 8` this is `1/7 ≈ 14.3%`;
* Leontief, one sector: total intensity `ε = d + a ε` gives `ε = d/(1 - a)`, the sum of the
  direct and all indirect rounds `d(1 + a + a² + …)`; the truncation error after `n` rounds is
  `d aⁿ/(1 - a)`;
* unit conversions in the article (MJ ↔ kWh, TJ, GJ, kg CO₂ per MJ);
* PV energy payback: 1319.5 kWh/m² over `0.18 × 0.8 × 1000` kWh/m²/yr ≈ 9.2 years
  in a UK-like climate and about half that in Israel.
-/

namespace WikiPhysics.EmbodiedEnergy

open WikiPhysics

/-- Energy invested per unit of net energy. -/
theorem eroei_addon (E R : ℝ) (hE : E ≠ 0) (hR : R ≠ 0) (hR1 : R - 1 ≠ 0) :
    (E / R) / (E - E / R) = 1 / (R - 1) := by
  have : E - E / R = E * (R - 1) / R := by field_simp <;> ring
  rw [this]; field_simp <;> ring

theorem eroei_eight : (0.142 : ℝ) < 1 / (8 - 1) ∧ (1 : ℝ) / (8 - 1) < 0.143 := by
  constructor <;> norm_num

/-- Leontief (one sector): `ε = d + a ε` with `a ≠ 1` gives `ε = d/(1-a)`. -/
theorem leontief (d a ε : ℝ) (ha : a ≠ 1) (h : ε = d + a * ε) : ε = d / (1 - a) := by
  have h1 : 1 - a ≠ 0 := sub_ne_zero.mpr (Ne.symm ha)
  rw [eq_div_iff h1]; linarith

/-- After `n` rounds of suppliers, `d (1 + a + … + aⁿ⁻¹)` misses exactly `d aⁿ/(1-a)`. -/
theorem leontief_rounds (d a : ℝ) (ha : a ≠ 1) (n : ℕ) :
    d / (1 - a) - d * (∑ i ∈ Finset.range n, a ^ i) = d * a ^ n / (1 - a) := by
  have h1 : 1 - a ≠ 0 := sub_ne_zero.mpr (Ne.symm ha)
  have h2 : a - 1 ≠ 0 := sub_ne_zero.mpr ha
  rw [geom_sum_eq ha n]
  field_simp <;> ring

/-- Conversions: 4750 MJ ≈ 1319.4 kWh; 0.27 TJ = 75 000 kWh; 12% of 545 GJ ≈ 18 167 kWh;
`1/0.098 ≈ 10.204` MJ per kg CO₂. -/
theorem conversions :
    (1319.4 : ℝ) < 4750 / 3.6 ∧ (4750 : ℝ) / 3.6 < 1319.5 ∧
    (0.27e12 : ℝ) / 3.6e6 = 75000 ∧
    (18166 : ℝ) < 0.12 * 545e9 / 3.6e6 ∧ (0.12 : ℝ) * 545e9 / 3.6e6 < 18167 ∧
    (10.204 : ℝ) < 1 / 0.098 ∧ (1 : ℝ) / 0.098 < 10.205 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- PV payback: monocrystalline (1319.5 kWh/m²), 18% efficiency, 0.8 system factor:
at 1000 kWh/m²/yr ≈ 9.2 years; at 2000 kWh/m²/yr ≈ 4.6 years. -/
theorem pv_payback : (9.1 : ℝ) < 1319.5 / (0.18 * 0.8 * 1000) ∧ (1319.5 : ℝ) / (0.18 * 0.8 * 1000) < 9.2 ∧
    (4.5 : ℝ) < 1319.5 / (0.18 * 0.8 * 2000) ∧ (1319.5 : ℝ) / (0.18 * 0.8 * 2000) < 4.6 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Electricity primary-energy factors: 2.58 ↔ 38.8%, 1.8 ↔ 55.6%. -/
theorem primary_factors : (0.387 : ℝ) < 1 / 2.58 ∧ (1 : ℝ) / 2.58 < 0.388 ∧
    (0.555 : ℝ) < 1 / 1.8 ∧ (1 : ℝ) / 1.8 < 0.556 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

end WikiPhysics.EmbodiedEnergy
