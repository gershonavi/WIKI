import WikiPhysics.Basic

/-!
# Chemical thermodynamics (תרמודינמיקה כימית)

**Experimental axioms** (CODATA Key Values for Thermodynamics, 1989, with their published bars):
`Δ_fH°(H₂O, l) = −285.830 ± 0.040 kJ/mol`, `S°(H₂O, l) = 69.95 ± 0.03`,
`S°(H₂, g) = 130.680 ± 0.003`, `S°(O₂, g) = 205.152 ± 0.005 J/(mol K)`.
Theory: `Δ_rG° = Δ_rH° − TΔ_rS°` and `E° = −Δ_rG°/(nF)` with `n = 2`, `F = N_A e` (exact).
`fuel_cell_within_error_bar` proves that the derived standard potential of the hydrogen–oxygen
cell lies in `1.229 ± 0.0005 V`; this bar is **ours** — it is only the rounding of the tabulated
value 1.229 V (the propagated CODATA uncertainty, about ±0.0003 V, fits inside it).

Other exact checks (tabulated enthalpies and entropies used as plain input numbers):
* `ΔU = ΔH − Δn_gas RT` for methane combustion (`Δn_gas = −2`), between −885.35 and −885.33 kJ/mol;
* Hess's law: `−393.51 − 2·285.830 + 74.87 = −890.30` kJ/mol;
* ammonia synthesis: `ΔS° = −198.75 J/(mol K)`, `ΔG°(298.15 K)` between −32.97 and −32.96 kJ/mol,
  `ΔG° = 0` at `T = ΔH/ΔS = 464 K`, and `ln K = −ΔG°/(RT)` between 13.29 and 13.30;
* the reaction quotient: for `aA + bB → cC`, `Σ ν (μ° + RT ln x) = ΔG° + RT ln(x_C^c/(x_A^a x_B^b))`;
* for `A ⇌ B` in ideal mixture, `ΔG° + RT ln(ξ/(1−ξ)) = 0` when `ξ/(1−ξ) = exp(−ΔG°/(RT))`;
* Daniell cell: `2 F × 1.10 V` between 212.26 and 212.28 kJ/mol.
-/

namespace WikiPhysics.ChemicalThermodynamics

open WikiPhysics Real

/-- Gas constant `R = N_A k_B` (exact in the SI), J/(mol K). -/
noncomputable def Rgas : ℝ := NA * kB
/-- Faraday constant `F = N_A e` (exact in the SI), C/mol. -/
noncomputable def Fday : ℝ := NA * e

axiom dHf_water : ℝ
axiom S_water : ℝ
axiom S_H2 : ℝ
axiom S_O2 : ℝ
noncomputable def dHf_water_bar : Bar := pm (-285.830) 0.040
noncomputable def S_water_bar : Bar := pm 69.95 0.03
noncomputable def S_H2_bar : Bar := pm 130.680 0.003
noncomputable def S_O2_bar : Bar := pm 205.152 0.005
axiom dHf_water_mem : dHf_water_bar.mem dHf_water
axiom S_water_mem : S_water_bar.mem S_water
axiom S_H2_mem : S_H2_bar.mem S_H2
axiom S_O2_mem : S_O2_bar.mem S_O2

/-- `ΔG°` of `H₂ + ½ O₂ → H₂O(l)` in kJ/mol, at 298.15 K. -/
noncomputable def dG_water : ℝ := dHf_water - 298.15 * (S_water - S_H2 - S_O2 / 2) / 1000

/-- Standard cell potential `E° = −ΔG°/(2F)`, in volts. -/
noncomputable def E_cell : ℝ := -dG_water * 1000 / (2 * Fday)

/-- Our bar: the tabulated 1.229 V with its rounding, ±0.0005 V. -/
noncomputable def E_cell_bar : Bar := pm 1.229 0.0005

theorem fuel_cell_within_error_bar : E_cell_bar.mem E_cell := by
  obtain ⟨h1, h2⟩ := dHf_water_mem
  obtain ⟨s1, s2⟩ := S_water_mem
  obtain ⟨t1, t2⟩ := S_H2_mem
  obtain ⟨o1, o2⟩ := S_O2_mem
  simp only [dHf_water_bar, S_water_bar, S_H2_bar, S_O2_bar, pm] at h1 h2 s1 s2 t1 t2 o1 o2
  have hF : 2 * Fday = 192970.6642466200368 := by unfold Fday NA e; norm_num
  simp only [E_cell_bar, Bar.mem, pm, E_cell, dG_water]
  rw [hF]
  constructor
  · rw [le_div_iff₀ (by norm_num)]; linarith
  · rw [div_le_iff₀ (by norm_num)]; linarith

/-- `ΔU = ΔH − Δn RT` for `CH₄ + 2O₂ → CO₂ + 2H₂O(l)` (`Δn = −2`), kJ/mol. -/
theorem methane_dU :
    -885.35 < -890.30 - (-2) * Rgas * 298.15 / 1000 ∧
      -890.30 - (-2) * Rgas * 298.15 / 1000 < -885.33 := by
  unfold Rgas NA kB; constructor <;> norm_num

theorem hess_methane : (-393.51 : ℝ) - 2 * 285.830 + 74.87 = -890.30 := by norm_num

def dH_NH3 : ℝ := -92.22
def dS_NH3 : ℝ := 2 * 192.45 - 191.61 - 3 * 130.68

theorem ammonia_entropy : dS_NH3 = -198.75 := by unfold dS_NH3; norm_num

theorem ammonia_gibbs :
    -32.97 < dH_NH3 - 298.15 * dS_NH3 / 1000 ∧ dH_NH3 - 298.15 * dS_NH3 / 1000 < -32.96 := by
  unfold dH_NH3 dS_NH3; constructor <;> norm_num

theorem ammonia_crossover : dH_NH3 * 1000 / dS_NH3 = 464 := by
  unfold dH_NH3 dS_NH3; norm_num

theorem ammonia_lnK :
    13.29 < -(dH_NH3 - 298.15 * dS_NH3 / 1000) * 1000 / (Rgas * 298.15) ∧
      -(dH_NH3 - 298.15 * dS_NH3 / 1000) * 1000 / (Rgas * 298.15) < 13.30 := by
  unfold dH_NH3 dS_NH3 Rgas NA kB
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

/-- The reaction quotient from ideal chemical potentials, `aA + bB → cC`. -/
theorem reaction_quotient (a b c RT μA μB μC xA xB xC : ℝ)
    (hA : 0 < xA) (hB : 0 < xB) (hC : 0 < xC) :
    c * (μC + RT * Real.log xC) - a * (μA + RT * Real.log xA) - b * (μB + RT * Real.log xB) =
      (c * μC - a * μA - b * μB) + RT * Real.log (xC ^ c / (xA ^ a * xB ^ b)) := by
  have pA := Real.rpow_pos_of_pos hA a
  have pB := Real.rpow_pos_of_pos hB b
  have pC := Real.rpow_pos_of_pos hC c
  rw [Real.log_div pC.ne' (mul_pos pA pB).ne', Real.log_mul pA.ne' pB.ne',
    Real.log_rpow hC, Real.log_rpow hA, Real.log_rpow hB]
  ring

/-- Equilibrium of `A ⇌ B`: zero affinity when `ξ/(1−ξ) = K`. -/
theorem equilibrium_extent (dG0 RT r : ℝ) (hRT : RT ≠ 0) (hr : r = Real.exp (-dG0 / RT)) :
    dG0 + RT * Real.log r = 0 := by
  rw [hr, Real.log_exp]
  field_simp <;> ring

/-- Daniell cell: `−ΔG = nFE` with `n = 2`, `E = 1.10 V`, in kJ/mol. -/
theorem daniell_gibbs : 212.26 < 2 * Fday * 1.10 / 1000 ∧ 2 * Fday * 1.10 / 1000 < 212.28 := by
  unfold Fday NA e; constructor <;> norm_num

end WikiPhysics.ChemicalThermodynamics
