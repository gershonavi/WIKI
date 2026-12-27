import Mathlib

/-!
# Pyroelectricity (פירואלקטריות)

What is checked:
* `class_counts`: of the 32 crystallographic point groups, 11 are centrosymmetric, leaving 21;
  removing the group 432 leaves 20 piezoelectric classes; the list of polar classes
  `1, 2, m, mm2, 3, 3m, 4, 4mm, 6, 6mm` has 10 entries (`polar_count`).
* `neumann_inversion`: if inversion symmetry forces `p = −p`, then `p = 0`.
* `plate_charge`, `plate_capacitance`, `plate_voltage`: for a LiTaO₃ plate (`p = 2.3e-4 C/m² K`,
  `ε_r = 47`, area 1 cm², thickness 0.1 mm) heated by 1 K, `Q = 2.3e-8 C`, `C` lies between
  4.16e-10 and 4.17e-10 F, and `V = Q/C` lies between 55.2 and 55.3 V.
* `voltage_formula`: `pAΔT/(ε₀ε_r A/d) = pΔT d/(ε₀ε_r)` (the area cancels).
* `current_example`: `I = pA dT/dt = 2.3e-9 A` for `dT/dt = 0.1 K/s`.
* `electrocaloric_example`: `ΔT = T p ΔE / c_V` for `T = 300 K`, `ΔE = 1e6 V/m`,
  `c_V = 7450·424 J/m³ K` lies between 0.021 and 0.022 K.
* `landau_coefficient`: if `P² = k(T_c − T)` then differentiating, `2P·P' = −k`, so the
  pyroelectric coefficient `p = −P' = k/(2P)`.
* `figures_of_merit`: `F_I = p/c_V` lies between 7.2e-11 and 7.3e-11 m/V, and
  `F_V = F_I/(ε₀ε_r)` between 0.17 and 0.18 m²/C.

**No experimental axiom.** The article's numbers illustrate formulas with material constants of
LiTaO₃ (`p`, `ε_r`, density, specific heat), which are inputs quoted from memory; no measured
quantity is predicted from theory.
Not checked: Neumann's principle for the other point groups, the thermodynamic Maxwell relation
itself, Landau theory, and the figure.
-/

namespace WikiPhysics.Pyroelectricity

noncomputable section

theorem class_counts : (32 : ℕ) - 11 = 21 ∧ (21 : ℕ) - 1 = 20 := by
  constructor <;> norm_num

theorem polar_count : ["1", "2", "m", "mm2", "3", "3m", "4", "4mm", "6", "6mm"].length = 10 := by
  rfl

theorem neumann_inversion (p : ℝ) (h : p = -p) : p = 0 := by linarith

def eps0 : ℝ := 8.8541878128e-12

theorem plate_charge : (2.3e-4 : ℝ) * 1e-4 * 1 = 2.3e-8 := by norm_num

theorem plate_capacitance : (4.16e-10 : ℝ) < eps0 * 47 * 1e-4 / 1e-4 ∧ eps0 * 47 * 1e-4 / 1e-4 < 4.17e-10 := by
  unfold eps0; constructor <;> norm_num

theorem plate_voltage :
    (55.2 : ℝ) < 2.3e-8 / (eps0 * 47 * 1e-4 / 1e-4) ∧ 2.3e-8 / (eps0 * 47 * 1e-4 / 1e-4) < 55.3 := by
  unfold eps0; constructor <;> norm_num

theorem voltage_formula (p A dT e d : ℝ) (hA : A ≠ 0) (he : e ≠ 0) (hd : d ≠ 0) :
    p * A * dT / (e * A / d) = p * dT * d / e := by
  first | (field_simp; ring) | field_simp

theorem current_example : (2.3e-4 : ℝ) * 1e-4 * 0.1 = 2.3e-9 := by norm_num

theorem electrocaloric_example :
    (0.021 : ℝ) < 300 * 2.3e-4 * 1e6 / (7450 * 424) ∧ 300 * 2.3e-4 * 1e6 / (7450 * 424) < (0.022 : ℝ) := by
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

theorem landau_coefficient (k P P' : ℝ) (hP : P ≠ 0) (h : 2 * P * P' = -k) : -P' = k / (2 * P) := by
  rw [eq_div_iff (mul_ne_zero two_ne_zero hP)]
  linear_combination (-1 : ℝ) * h

theorem figures_of_merit :
    (7.2e-11 : ℝ) < 2.3e-4 / (7450 * 424) ∧ 2.3e-4 / (7450 * 424) < (7.3e-11 : ℝ) ∧
    (0.17 : ℝ) < 2.3e-4 / (7450 * 424) / (eps0 * 47) ∧ 2.3e-4 / (7450 * 424) / (eps0 * 47) < 0.18 := by
  unfold eps0
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num
  · rw [lt_div_iff₀ (by norm_num), lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num), div_lt_iff₀ (by norm_num)]; norm_num

end

end WikiPhysics.Pyroelectricity
