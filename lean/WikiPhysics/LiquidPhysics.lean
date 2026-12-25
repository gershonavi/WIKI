import WikiPhysics.Basic

/-!
# Physics of liquids (פיזיקה של נוזלים)

Experimental axioms: the critical point of argon (NIST reference values, Tegeler, Span and
Wagner 1999): `T_c = 150.687 K`, `p_c = 4.863 MPa`, `ρ_c = 13.407 mol/L`. The bars
(`±0.015 K`, `±0.003 MPa`, `±0.05 mol/L`) are **ours** (conservative, around the reference
values).

Theory and checks:
* van der Waals: at `V = 3b`, `RT = 8a/(27b)` the pressure is `a/(27b²)` and the first and
  second derivatives of `p(V)` vanish; hence `Z_c = p_cV_c/(RT_c) = 3/8`;
* the measured compressibility factor `Z_c = p_c/(ρ_c R T_c)` lies in `(0.288, 0.291)`
  (propagation of the bars), so the van der Waals value `3/8` is **excluded**.
-/

namespace WikiPhysics.LiquidPhysics

open WikiPhysics

/-- Pressure of the van der Waals gas at the critical point. -/
theorem vdw_pressure (a b : ℝ) (hb : b ≠ 0) :
    (8 * a / (27 * b)) / (3 * b - b) - a / (3 * b) ^ 2 = a / (27 * b ^ 2) := by
  have h1 : 3 * b - b = 2 * b := by ring
  rw [h1]
  first
  | (field_simp; ring)
  | field_simp

/-- `dp/dV = −RT/(V − b)² + 2a/V³ = 0` at the critical point. -/
theorem vdw_first (a b : ℝ) (hb : b ≠ 0) :
    -(8 * a / (27 * b)) / (3 * b - b) ^ 2 + 2 * a / (3 * b) ^ 3 = 0 := by
  have h1 : 3 * b - b = 2 * b := by ring
  rw [h1]
  first
  | (field_simp; ring)
  | field_simp

/-- `d²p/dV² = 2RT/(V − b)³ − 6a/V⁴ = 0` at the critical point. -/
theorem vdw_second (a b : ℝ) (hb : b ≠ 0) :
    2 * (8 * a / (27 * b)) / (3 * b - b) ^ 3 - 6 * a / (3 * b) ^ 4 = 0 := by
  have h1 : 3 * b - b = 2 * b := by ring
  rw [h1]
  first
  | (field_simp; ring)
  | field_simp

theorem vdw_Zc (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (a / (27 * b ^ 2)) * (3 * b) / (8 * a / (27 * b)) = 3 / 8 := by
  first
  | (field_simp; ring)
  | field_simp

axiom Tc : ℝ
axiom Tc_bar : (150.687 - 0.015:ℝ) ≤ Tc ∧ Tc ≤ 150.687 + 0.015
axiom pc : ℝ
axiom pc_bar : (4.863e6 - 0.003e6:ℝ) ≤ pc ∧ pc ≤ 4.863e6 + 0.003e6
axiom rhoc : ℝ
axiom rhoc_bar : (13407 - 50:ℝ) ≤ rhoc ∧ rhoc ≤ 13407 + 50

noncomputable def Zc : ℝ := pc / (rhoc * R * Tc)

theorem Zc_bounds : (0.288:ℝ) < Zc ∧ Zc < 0.291 := by
  unfold Zc R kB NA
  have hT := Tc_bar
  have hp := pc_bar
  have hr := rhoc_bar
  have hpos : 0 < rhoc * (1.380649e-23 * 6.02214076e23) * Tc := by
    have : 0 < rhoc := by linarith [hr.1]
    have : 0 < Tc := by linarith [hT.1]
    positivity
  have r1 : (13357:ℝ) ≤ rhoc := by linarith [hr.1]
  have r2 : rhoc ≤ (13457:ℝ) := by linarith [hr.2]
  have t1 : (150.672:ℝ) ≤ Tc := by linarith [hT.1]
  have t2 : Tc ≤ (150.702:ℝ) := by linarith [hT.2]
  have hprod_lo : (13357:ℝ) * 150.672 ≤ rhoc * Tc :=
    mul_le_mul r1 t1 (by norm_num) (by linarith)
  have hprod_hi : rhoc * Tc ≤ (13457:ℝ) * 150.702 :=
    mul_le_mul r2 t2 (by linarith) (by norm_num)
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

theorem vdw_outside : 0.291 < (3 / 8 : ℝ) := by norm_num

end WikiPhysics.LiquidPhysics
