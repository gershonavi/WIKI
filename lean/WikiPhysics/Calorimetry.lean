import WikiPhysics.Basic

/-!
# Calorimetry (קלורימטריה)

**No experimental axiom.** The article is about the method and the theory of calorimetry
(heat capacities, latent heats with respect to volume and pressure, the constant-volume
and constant-pressure relations). Its numbers are worked examples, not comparisons with a
single published measurement. The file checks:
* Richmann's law of mixtures for two bodies of the same substance;
* Mayer's relation from the general formula `C_P − C_V = T (∂P/∂T)_V (∂V/∂T)_P`:
  for an ideal gas (`PV = nRT`, `(∂P/∂T)_V = nR/V`, `(∂V/∂T)_P = nR/P`) it equals `nR`;
* Clausius equality for the Carnot cycle `Q_h/T_h = Q_c/T_c` and the efficiency
  `1 − T_c/T_h = 0.4` for 500 K and 300 K;
* the bomb-calorimeter correction `ΔH − ΔU = Δn_gas R T` for benzoic acid
  (`Δn = −1/2`, `T = 298.15 K`): between −1.2395 and −1.2394 kJ/mol;
* the ice calorimeter: 10 kJ melt `10000/333.55 ≈ 29.98 g` of ice.
-/

namespace WikiPhysics.Calorimetry

open WikiPhysics

/-- Richmann (1750): `m₁(T_f − T₁) + m₂(T_f − T₂) = 0` gives the weighted mean. -/
theorem richmann (m1 m2 T1 T2 Tf : ℝ) (hm : m1 + m2 ≠ 0)
    (h : m1 * (Tf - T1) + m2 * (Tf - T2) = 0) : Tf = (m1 * T1 + m2 * T2) / (m1 + m2) := by
  rw [eq_div_iff hm]
  linear_combination h

/-- Mayer's relation: `T (∂P/∂T)_V (∂V/∂T)_P = nR` for an ideal gas. -/
theorem mayer (n R T P V dPdT dVdT : ℝ) (hnR : n * R ≠ 0)
    (h : P * V = n * R * T) (h1 : dPdT * V = n * R) (h2 : dVdT * P = n * R) :
    T * dPdT * dVdT = n * R := by
  have h3 : (T * dPdT * dVdT) * (n * R) = (n * R) * (n * R) := by
    linear_combination (-(dPdT * dVdT)) * h + (dVdT * P) * h1 + (n * R) * h2
  exact mul_right_cancel₀ hnR h3

/-- Carnot cycle: with the same volume ratio on both isotherms, `Q_h/T_h = Q_c/T_c`. -/
theorem clausius_equality (n R Th Tc L : ℝ) (hh : Th ≠ 0) (hc : Tc ≠ 0) :
    (n * R * Th * L) / Th = (n * R * Tc * L) / Tc := by
  field_simp

theorem carnot_efficiency : 1 - (300:ℝ) / 500 = 0.4 := by norm_num

/-- `Δn R T` for the combustion of benzoic acid, in kJ/mol. -/
noncomputable def bomb_correction : ℝ := (-1 / 2) * R * 298.15 / 1000

theorem bomb_correction_value : (-1.2395:ℝ) < bomb_correction ∧ bomb_correction < -1.2394 := by
  unfold bomb_correction R kB NA; constructor <;> norm_num

/-- Ice calorimeter: grams of ice melted by 10 kJ (latent heat 333.55 J/g). -/
theorem ice_melted : (29.98:ℝ) < 10000 / 333.55 ∧ (10000:ℝ) / 333.55 < 29.99 := by
  constructor <;> norm_num

/-- Diatomic ideal gas: `C_V = 5R/2`, `C_P = 7R/2`, `γ = 7/5`. -/
theorem gamma_diatomic (R : ℝ) (hR : R ≠ 0) : (7 / 2 * R) / (5 / 2 * R) = 7 / 5 := by
  field_simp; norm_num

end WikiPhysics.Calorimetry
