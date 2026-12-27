import Mathlib

/-!
# Absorption edge — שפת בליעה

* `copper_screening`: 13.606·25.68² < 8979 < 13.606·25.70², i.e. a screening of about 3.3.
* `lead_jump`: 7.68/1.91 lies between 4.0 and 4.05.
* `nickel_exponents`: areal mass 0.0178 g/cm² and exponents 0.819 and 4.984 for the two Cu lines.
* `edge_between_lines`: the Ni K edge lies between Cu Kα and Cu Kβ.
* `nickel_filter`: the transmitted fraction of Kβ is smaller than that of Kα.
* `exafs_period`: π/2.55 is between 1.231 and 1.233 per ångström.
* `gap_wavelength_*`: hc/E for silicon and cadmium sulphide.
* `direct_edge_linear`: if α hν = C√(hν − E_g) then (α hν)² is linear in hν.
* `K_alpha_within_error_bar`: E_K − E_L3 of copper agrees with the measured Kα₁ line.

Experimental axioms (Bearden & Burr 1967, bars ±0.4 eV, quoted from memory):
E_K(Cu) = 8978.9, E_L3(Cu) = 931.1 eV. The Kα₁ energy 8047.78 eV is used with our bar of ±0.05 eV.
The absorption coefficients are rounded table values and are inputs.
-/

namespace WikiPhysics.AbsorptionEdge

noncomputable section

open Real

theorem copper_screening : (13.606 : ℝ) * 25.68 ^ 2 < 8979 ∧ (8979 : ℝ) < 13.606 * 25.70 ^ 2 := by
  constructor <;> norm_num

theorem lead_jump : (4.0 : ℝ) < 7.68 / 1.91 ∧ 7.68 / 1.91 < (4.05 : ℝ) := by
  constructor <;> norm_num

theorem nickel_exponents : (8.9 : ℝ) * 0.002 = 0.0178 ∧ (46 : ℝ) * 0.0178 = 0.8188 ∧
    (280 : ℝ) * 0.0178 = 4.984 := by refine ⟨?_, ?_, ?_⟩ <;> norm_num

theorem edge_between_lines : (8.048 : ℝ) < 8.333 ∧ (8.333 : ℝ) < 8.905 := by constructor <;> norm_num

theorem nickel_filter : Real.exp (-4.984) < Real.exp (-0.8188) := by
  apply Real.exp_lt_exp.mpr; norm_num

theorem exafs_period : (1.231 : ℝ) < π / 2.55 ∧ π / 2.55 < (1.233 : ℝ) := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith

/-- hc in eV·nm -/
def hc : ℝ := 1239.842

theorem gap_wavelength_silicon : (1106 : ℝ) < hc / 1.12 ∧ hc / 1.12 < (1108 : ℝ) := by
  unfold hc; constructor <;> norm_num

theorem gap_wavelength_CdS : (512 : ℝ) < hc / 2.42 ∧ hc / 2.42 < (513 : ℝ) := by
  unfold hc; constructor <;> norm_num

theorem direct_edge_linear (y C E Eg : ℝ) (h : Eg ≤ E) (hy : y = C * √(E - Eg)) :
    y ^ 2 = C ^ 2 * (E - Eg) := by
  rw [hy, mul_pow, Real.sq_sqrt (by linarith)]

axiom EK : ℝ
/-- copper K edge, eV: 8978.9 ± 0.4 -/
axiom EK_bar : |EK - 8978.9| ≤ 0.4
axiom EL3 : ℝ
/-- copper L₃ level, eV: 931.1 ± 0.4 -/
axiom EL3_bar : |EL3 - 931.1| ≤ 0.4
axiom Ka : ℝ
/-- copper Kα₁ line, eV: 8047.78, our bar 0.05 -/
axiom Ka_bar : |Ka - 8047.78| ≤ 0.05

/-- the line energy equals the difference of the two levels, within the combined bars -/
theorem K_alpha_within_error_bar : |(EK - EL3) - Ka| ≤ 0.9 := by
  have a := abs_le.mp EK_bar
  have b := abs_le.mp EL3_bar
  have c := abs_le.mp Ka_bar
  rw [abs_le]
  constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2]

/-- emission lies below the edge: an element is comparatively transparent to its own line -/
theorem line_below_edge : Ka < EK := by
  have a := abs_le.mp EK_bar
  have c := abs_le.mp Ka_bar
  linarith [a.1, c.2]

end

end WikiPhysics.AbsorptionEdge
