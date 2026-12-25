import WikiPhysics.Basic

/-!
# Acoustomagnetoelectric effect (אפקט אקוסטו-מגנטו-חשמלי)

**No experimental axiom.** The article explains the mechanism and evaluates orders of
magnitude. The file checks:
* the Weinreich relation from momentum balance: absorbed power `αI` per volume carries
  momentum `αI/v_s` per unit time; equating it to the force `n e E_eff` gives
  `E_eff = αI/(n e v_s)`, and `σ E_eff = (n e μ) E_eff = μ α I / v_s`;
* the worked example: `μ = 0.1 m²/(V s)`, `α = 1000 m⁻¹`, `I = 10⁴ W/m²`,
  `v_s = 5000 m/s` gives `j = 200 A/m²`; with `σ = 16 S/m` the field is `12.5 V/m`;
* the transverse (Hall-like) field in a weak field is `μ B` times the drag field:
  `0.1 · 1 · 12.5 = 1.25 V/m`.
-/

namespace WikiPhysics.AcoustomagnetoelectricEffect

theorem weinreich (n q μ α I v : ℝ) (hn : n ≠ 0) (hq : q ≠ 0) (hv : v ≠ 0) :
    (n * q * μ) * (α * I / (n * q * v)) = μ * α * I / v := by
  first
  | (field_simp; ring)
  | field_simp

theorem current_example : (0.1:ℝ) * 1000 * 1e4 / 5000 = 200 := by norm_num
theorem field_example : (200:ℝ) / 16 = 12.5 := by norm_num
theorem transverse_example : (0.1:ℝ) * 1 * 12.5 = 1.25 := by norm_num

end WikiPhysics.AcoustomagnetoelectricEffect
