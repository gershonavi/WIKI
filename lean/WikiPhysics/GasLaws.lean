import WikiPhysics.Basic

/-!
# Gas laws

Checks for the Hebrew article "חוקי הגזים":

* Boyle's 1662 table (22 rows, readings to 1/16 inch): every product `P V` lies between 1398
  and 1416, i.e. within 0.8 % of the mean 1409;
* Torricelli: 760 mm of mercury is one standard atmosphere, `ρ g h ≈ 101 325 Pa`;
* kinetic theory: `P = N m ⟨v²⟩ / 3V` gives `P V` independent of `V` (Boyle);
* the combined law `P₁V₁/T₁ = P₂V₂/T₂` from Boyle followed by Charles;
* Charles's extrapolation to absolute zero and Gay-Lussac's 1802 coefficient 1/266.66;
* molar volume at 0 °C and 1 atm, `R T / P`, between 22.413 and 22.415 L, from the exact
  SI constants; the CODATA 2014 value 8.3144598(48) quoted by the English article contains the
  exact 2019 value inside its error bar;
* Dalton's and Amagat's laws for ideal-gas mixtures;
* Graham's law: equal mean kinetic energies give `v₁/v₂ = √(M₂/M₁)`; hydrogen effuses ≈ 3.98
  times faster than oxygen; the rms speed of nitrogen at 0 °C is ≈ 493 m/s;
* van der Waals: the critical point `v_c = 3b`, `T_c = 8a/27Rb`, `P_c = a/27b²` is where
  `∂p/∂v = ∂²p/∂v² = 0`, with `Z_c = 3/8`; for CO₂ the measured `Z_c` (axioms with error bars,
  NIST) is below 0.28, so `Z_c = 3/8` is outside the error bar;
* Henry's law example (CO₂ in a soft drink).
-/

namespace WikiPhysics.GasLaws

open WikiPhysics

/-! ## Boyle's data -/

/-- Boyle 1662: air-column length (quarter-inches) × total pressure (inches Hg). -/
theorem boyle_table :
    (1398 : ℝ) ≤ 48 * (29 + 2/16) ∧ (48 : ℝ) * (29 + 2/16) ≤ 1416 ∧
    (1398 : ℝ) ≤ 46 * (30 + 9/16) ∧ (46 : ℝ) * (30 + 9/16) ≤ 1416 ∧
    (1398 : ℝ) ≤ 44 * (31 + 15/16) ∧ (44 : ℝ) * (31 + 15/16) ≤ 1416 ∧
    (1398 : ℝ) ≤ 42 * (33 + 8/16) ∧ (42 : ℝ) * (33 + 8/16) ≤ 1416 ∧
    (1398 : ℝ) ≤ 40 * (35 + 5/16) ∧ (40 : ℝ) * (35 + 5/16) ≤ 1416 ∧
    (1398 : ℝ) ≤ 38 * (37) ∧ (38 : ℝ) * (37) ≤ 1416 ∧
    (1398 : ℝ) ≤ 36 * (39 + 5/16) ∧ (36 : ℝ) * (39 + 5/16) ≤ 1416 ∧
    (1398 : ℝ) ≤ 34 * (41 + 10/16) ∧ (34 : ℝ) * (41 + 10/16) ≤ 1416 ∧
    (1398 : ℝ) ≤ 32 * (44 + 3/16) ∧ (32 : ℝ) * (44 + 3/16) ≤ 1416 ∧
    (1398 : ℝ) ≤ 30 * (47 + 1/16) ∧ (30 : ℝ) * (47 + 1/16) ≤ 1416 ∧
    (1398 : ℝ) ≤ 28 * (50 + 5/16) ∧ (28 : ℝ) * (50 + 5/16) ≤ 1416 ∧
    (1398 : ℝ) ≤ 26 * (54 + 5/16) ∧ (26 : ℝ) * (54 + 5/16) ≤ 1416 ∧
    (1398 : ℝ) ≤ 24 * (58 + 13/16) ∧ (24 : ℝ) * (58 + 13/16) ≤ 1416 ∧
    (1398 : ℝ) ≤ 23 * (61 + 5/16) ∧ (23 : ℝ) * (61 + 5/16) ≤ 1416 ∧
    (1398 : ℝ) ≤ 22 * (64 + 1/16) ∧ (22 : ℝ) * (64 + 1/16) ≤ 1416 ∧
    (1398 : ℝ) ≤ 21 * (67 + 1/16) ∧ (21 : ℝ) * (67 + 1/16) ≤ 1416 ∧
    (1398 : ℝ) ≤ 20 * (70 + 11/16) ∧ (20 : ℝ) * (70 + 11/16) ≤ 1416 ∧
    (1398 : ℝ) ≤ 19 * (74 + 2/16) ∧ (19 : ℝ) * (74 + 2/16) ≤ 1416 ∧
    (1398 : ℝ) ≤ 18 * (77 + 14/16) ∧ (18 : ℝ) * (77 + 14/16) ≤ 1416 ∧
    (1398 : ℝ) ≤ 16 * (87 + 14/16) ∧ (16 : ℝ) * (87 + 14/16) ≤ 1416 ∧
    (1398 : ℝ) ≤ 14 * (100 + 7/16) ∧ (14 : ℝ) * (100 + 7/16) ≤ 1416 ∧
    (1398 : ℝ) ≤ 12 * (117 + 9/16) ∧ (12 : ℝ) * (117 + 9/16) ≤ 1416 := by
  norm_num

theorem boyle_spread : (1416 : ℝ) / 1409 < 1.005 ∧ (1 : ℝ) - 1398 / 1409 < 0.008 := by norm_num

/-- Torricelli's column: 760 mm of mercury (13 595.1 kg/m³) under standard gravity. -/
theorem torricelli : (101324 : ℝ) < 13595.1 * 9.80665 * 0.760 ∧
    (13595.1 : ℝ) * 9.80665 * 0.760 < 101326 := by norm_num

/-- Kinetic theory: `P = N m ⟨v²⟩/(3V)` makes `P V` independent of the volume. -/
theorem kinetic_boyle (N m v2 V : ℝ) (hV : V ≠ 0) : N * m * v2 / (3 * V) * V = N * m * v2 / 3 := by
  field_simp <;> ring

/-! ## Combined law -/

/-- Boyle at `T₁` from state 1 to an intermediate state `(P₂, Vₓ)`, then Charles at `P₂`. -/
theorem combined (P1 V1 T1 P2 Vx V2 T2 : ℝ) (boyle : P1 * V1 = P2 * Vx)
    (charles : Vx / T1 = V2 / T2) : P1 * V1 / T1 = P2 * V2 / T2 := by
  rw [boyle, mul_div_assoc, charles, ← mul_div_assoc]

/-- Gay-Lussac's law follows from the combined law at fixed volume. -/
theorem gay_lussac (P1 P2 V T1 T2 : ℝ) (hV : V ≠ 0) (h : P1 * V / T1 = P2 * V / T2) :
    P1 / T1 = P2 / T2 := by
  have e1 : P1 * V / T1 = V * (P1 / T1) := by ring
  have e2 : P2 * V / T2 = V * (P2 / T2) := by ring
  rw [e1, e2] at h
  exact mul_left_cancel₀ hV h

/-! ## Absolute zero -/

/-- `V = V₀ (1 + t/273.15)` vanishes at `t = −273.15 °C` for every `V₀`. -/
theorem charles_zero (V0 : ℝ) : V0 * (1 + (-273.15) / 273.15) = 0 := by norm_num

/-- Gay-Lussac (1802) found an expansion of 100/266.66 = 0.375 between 0 and 100 °C; the
modern value 100/273.15 ≈ 0.366 is 2.4 % smaller, and his zero lies 6.49 °C too high. -/
theorem gay_lussac_1802 : (0.374 : ℝ) < 100 / 266.66 ∧ (100 : ℝ) / 266.66 < 0.376 ∧
    (0.366 : ℝ) < 100 / 273.15 ∧ (100 : ℝ) / 273.15 < 0.3661 ∧ (273.15 : ℝ) - 266.66 = 6.49 := by
  norm_num

/-! ## The gas constant and the molar volume -/

/-- Molar volume of an ideal gas at 273.15 K and 101 325 Pa, m³/mol. -/
theorem molar_volume : 0.022413 < R * 273.15 / 101325 ∧ R * 273.15 / 101325 < 0.022415 := by
  unfold R kB NA; norm_num

/-- The exact R = 8.314 462 618… J/(mol K) lies inside the CODATA 2014 bar 8.3144598(48). -/
theorem R_in_2014_bar : (pm 8.3144598 0.0000048).mem R := by
  unfold R kB NA; constructor <;> norm_num

/-! ## Mixtures -/

/-- Dalton: the partial pressures `nᵢ R T / V` add up to `(Σ nᵢ) R T / V`. -/
theorem dalton {ι : Type*} (s : Finset ι) (n : ι → ℝ) (Rg T V : ℝ) :
    ∑ i ∈ s, n i * Rg * T / V = (∑ i ∈ s, n i) * Rg * T / V := by
  rw [Finset.sum_div, Finset.sum_mul, Finset.sum_mul, Finset.sum_div]

/-- Amagat: the partial volumes `nᵢ R T / P` add up to `(Σ nᵢ) R T / P`. -/
theorem amagat {ι : Type*} (s : Finset ι) (n : ι → ℝ) (Rg T P : ℝ) :
    ∑ i ∈ s, n i * Rg * T / P = (∑ i ∈ s, n i) * Rg * T / P := dalton s n Rg T P

/-! ## Graham's law and molecular speeds -/

/-- Equal mean kinetic energies `m₁v₁² = m₂v₂²` give `(v₁/v₂)² = m₂/m₁`. -/
theorem graham (m1 m2 v1 v2 : ℝ) (h1 : 0 < m1) (hv : v2 ≠ 0) (h : m1 * v1 ^ 2 = m2 * v2 ^ 2) :
    (v1 / v2) ^ 2 = m2 / m1 := by
  rw [div_pow, div_eq_div_iff (pow_ne_zero 2 hv) h1.ne']
  linarith

/-- Hydrogen (2.016 g/mol) against oxygen (31.998 g/mol): √(31.998/2.016) is between 3.98
and 3.99. -/
theorem graham_H2_O2 : (3.98 : ℝ) ^ 2 < 31.998 / 2.016 ∧ (31.998 : ℝ) / 2.016 < 3.99 ^ 2 := by
  norm_num

/-- rms speed √(3RT/M) of N₂ (M = 28.014 g/mol) at 273.15 K is between 492 and 494 m/s. -/
theorem rms_N2 : (492 : ℝ) ^ 2 < 3 * R * 273.15 / 0.028014 ∧ 3 * R * 273.15 / 0.028014 < 494 ^ 2 := by
  unfold R kB NA; norm_num

/-! ## Van der Waals -/

/-- `∂p/∂v` of `p = RT/(v−b) − a/v²` vanishes at `v = 3b`, `T = 8a/(27Rb)`. -/
theorem vdw_first (a b Rg : ℝ) (hb : b ≠ 0) (hR : Rg ≠ 0) :
    -(Rg * (8 * a / (27 * Rg * b))) / (3 * b - b) ^ 2 + 2 * a / (3 * b) ^ 3 = 0 := by
  field_simp <;> ring

/-- `∂²p/∂v²` vanishes there too: the critical inflection point. -/
theorem vdw_second (a b Rg : ℝ) (hb : b ≠ 0) (hR : Rg ≠ 0) :
    2 * (Rg * (8 * a / (27 * Rg * b))) / (3 * b - b) ^ 3 - 6 * a / (3 * b) ^ 4 = 0 := by
  field_simp <;> ring

/-- The critical pressure is `a/(27 b²)`. -/
theorem vdw_pc (a b Rg : ℝ) (hb : b ≠ 0) (hR : Rg ≠ 0) :
    Rg * (8 * a / (27 * Rg * b)) / (3 * b - b) - a / (3 * b) ^ 2 = a / (27 * b ^ 2) := by
  field_simp <;> ring

/-- Universal critical compressibility of the van der Waals gas: `Z_c = P_c v_c/(R T_c) = 3/8`. -/
theorem vdw_Zc (a b Rg : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hR : Rg ≠ 0) :
    a / (27 * b ^ 2) * (3 * b) / (Rg * (8 * a / (27 * Rg * b))) = 3 / 8 := by
  field_simp <;> ring

/-- CO₂ with a = 0.3640 Pa m⁶/mol², b = 4.267 × 10⁻⁵ m³/mol: T_c ≈ 304 K, P_c ≈ 7.40 MPa. -/
theorem vdw_CO2 : 303 < 8 * 0.3640 / (27 * R * 4.267e-5) ∧ 8 * 0.3640 / (27 * R * 4.267e-5) < 305 ∧
    (7.39e6 : ℝ) < 0.3640 / (27 * (4.267e-5) ^ 2) ∧ (0.3640 : ℝ) / (27 * (4.267e-5) ^ 2) < 7.41e6 := by
  unfold R kB NA; norm_num

/-- Measured critical point of CO₂ (NIST): temperature, K. -/
axiom Tc_CO2 : ℝ
axiom Tc_CO2_bar : 304.12 ≤ Tc_CO2 ∧ Tc_CO2 ≤ 304.14
/-- Critical pressure, Pa. -/
axiom Pc_CO2 : ℝ
axiom Pc_CO2_bar : 7.376e6 ≤ Pc_CO2 ∧ Pc_CO2 ≤ 7.379e6
/-- Critical molar volume, m³/mol (from ρ_c = 467.6 kg/m³ and M = 44.01 g/mol). -/
axiom Vc_CO2 : ℝ
axiom Vc_CO2_bar : 9.40e-5 ≤ Vc_CO2 ∧ Vc_CO2 ≤ 9.43e-5

/-- The measured `Z_c` of CO₂ is below 0.28: the van der Waals value 3/8 is outside the bar. -/
theorem Zc_CO2_outside_error_bar : Pc_CO2 * Vc_CO2 / (R * Tc_CO2) < 0.28 ∧ (0.28 : ℝ) < 3 / 8 := by
  have hRpos : 0 < R := by unfold R kB NA; norm_num
  have h1 : Pc_CO2 * Vc_CO2 ≤ 7.379e6 * 9.43e-5 :=
    mul_le_mul Pc_CO2_bar.2 Vc_CO2_bar.2 (by linarith [Vc_CO2_bar.1]) (by norm_num)
  have h2 : R * 304.12 ≤ R * Tc_CO2 := mul_le_mul_of_nonneg_left Tc_CO2_bar.1 hRpos.le
  have hd : 0 < R * 304.12 := by positivity
  refine ⟨?_, by norm_num⟩
  calc Pc_CO2 * Vc_CO2 / (R * Tc_CO2) ≤ 7.379e6 * 9.43e-5 / (R * 304.12) :=
        div_le_div₀ (by norm_num) h1 hd h2
    _ < 0.28 := by unfold R kB NA; norm_num

/-! ## Henry's law -/

/-- CO₂ at 25 °C, k = 0.034 mol/(L atm), under 2.5 atm: 0.085 mol/L ≈ 3.7 g/L. -/
theorem henry_soda : (0.034 : ℝ) * 2.5 = 0.085 ∧ (3.7 : ℝ) < 0.085 * 44.01 ∧ (0.085 : ℝ) * 44.01 < 3.75 := by
  norm_num

end WikiPhysics.GasLaws
