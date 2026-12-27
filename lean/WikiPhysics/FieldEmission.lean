import WikiPhysics.Basic

/-!
# Field electron emission — פליטת שדה

Checks of the worked numbers in the article (the Fowler–Nordheim derivation itself is checked in
`FowlerNordheim.lean`).

* `tip_voltage`: a local field of 5 V/nm at a tip of radius 100 nm with the field factor
  F = V/(k r), k = 5, needs V = 2500 V.
* `fem_magnification`: the projection magnification R/(β r) with R = 0.1 m, β = 1.5, r = 100 nm is
  6.6e5–6.7e5. `fem_resolution`: the resolution 2 β r √(E_t/eV) with E_t = 0.2 eV, V = 2500 V is
  2.68–2.69 nm. The integral ∫₀¹ du/√(1 − u) = 2 used in the derivation is not formalised.
* `cfe_temperature_limit`: the working limit k_B T < 0.7 d with d = 0.23 eV is 1868–1869 K.
* `schottky_lowering_5`, `schottky_lowering_01`: √((1.44 eV nm) F) is 2.68–2.69 eV at 5 V/nm and
  0.379–0.380 eV at 0.1 V/nm; `scaled_field`: f = (1.44 eV nm) F/φ² = 0.3555–0.3556 for
  F = 5 V/nm, φ = 4.5 eV. The value 1.44 eV nm for e²/(4πε₀) is an input (ε₀ is not exact in SI).
* `richardson_constant`: A = 4π m_e e k_B²/h³ is 1.2016e6–1.2018e6 A m⁻² K⁻², using exact e, k_B, h
  and the CODATA 2022 axiom for m_e from `Basic`.
* `phi_over_kT_2500`, `phi_over_kT_1800`, `schottky_gain_exponent`: φ/kT for φ = 4.5 eV is
  20.88–20.89 at 2500 K and 29.01–29.02 at 1800 K; Δφ/kT for Δφ = 0.3795 eV at 1800 K is 2.44–2.45.
  The exponentials themselves (e⁻²⁰·⁸⁹ etc.) are not evaluated in Lean.

No experimental axiom of its own: emission currents depend on the unknown local field enhancement and
surface state, so no measured current is compared with a prediction here.
-/

namespace WikiPhysics.FieldEmission

noncomputable section

open WikiPhysics

theorem tip_voltage : (5e9 : ℝ) * 5 * 100e-9 = 2500 := by norm_num

theorem fem_magnification :
    (6.6e5 : ℝ) < 0.1 / (1.5 * 100e-9) ∧ (0.1 : ℝ) / (1.5 * 100e-9) < 6.7e5 := by
  constructor <;> norm_num

theorem fem_resolution :
    (2.68e-9 : ℝ) < 2 * 1.5 * 100e-9 * Real.sqrt (0.2 / 2500) ∧
      2 * 1.5 * 100e-9 * Real.sqrt (0.2 / 2500) < (2.69e-9 : ℝ) := by
  have s1 : (8.94e-3 : ℝ) < Real.sqrt (0.2 / 2500) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have s2 : Real.sqrt (0.2 / 2500) < (8.95e-3 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> nlinarith

/-- Boltzmann constant in eV/K. -/
def kBeV : ℝ := kB / e

theorem cfe_temperature_limit :
    (1868 : ℝ) < 0.7 * 0.23 / kBeV ∧ 0.7 * 0.23 / kBeV < 1869 := by
  unfold kBeV kB e; constructor <;> norm_num

theorem schottky_lowering_5 :
    (2.68 : ℝ) < Real.sqrt (1.44 * 5) ∧ Real.sqrt (1.44 * 5) < 2.69 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem schottky_lowering_01 :
    (0.379 : ℝ) < Real.sqrt (1.44 * 0.1) ∧ Real.sqrt (1.44 * 0.1) < 0.380 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem scaled_field : (0.3555 : ℝ) < 1.44 * 5 / 4.5 ^ 2 ∧ (1.44 : ℝ) * 5 / 4.5 ^ 2 < 0.3556 := by
  constructor <;> norm_num

/-- Richardson constant A = 4π m_e e k_B² / h³. -/
def richardsonA : ℝ := 4 * Real.pi * m_e * e * kB ^ 2 / h ^ 3

theorem richardson_constant : (1.2016e6 : ℝ) < richardsonA ∧ richardsonA < 1.2018e6 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hm := m_e_bar
  have hmp := m_e_pos
  have lo : (3.1415 : ℝ) * 9.1093837111e-31 < Real.pi * m_e :=
    mul_lt_mul p1 hm.1 (by norm_num) (le_of_lt Real.pi_pos)
  have hi : Real.pi * m_e < (3.1416 : ℝ) * 9.1093837167e-31 := by
    have := mul_le_mul_of_nonneg_left hm.2 (le_of_lt Real.pi_pos)
    nlinarith
  have e1 : richardsonA = (Real.pi * m_e) * (4 * e * kB ^ 2 / h ^ 3) := by
    unfold richardsonA; ring
  rw [e1]
  unfold e kB h
  constructor <;> nlinarith

theorem phi_over_kT_2500 : (20.88 : ℝ) < 4.5 / (kBeV * 2500) ∧ 4.5 / (kBeV * 2500) < 20.89 := by
  unfold kBeV kB e; constructor <;> norm_num

theorem phi_over_kT_1800 : (29.01 : ℝ) < 4.5 / (kBeV * 1800) ∧ 4.5 / (kBeV * 1800) < 29.02 := by
  unfold kBeV kB e; constructor <;> norm_num

theorem schottky_gain_exponent :
    (2.44 : ℝ) < 0.3795 / (kBeV * 1800) ∧ 0.3795 / (kBeV * 1800) < 2.45 := by
  unfold kBeV kB e; constructor <;> norm_num

end

end WikiPhysics.FieldEmission
