import WikiPhysics.Basic

/-!
# Indium antimonide (אינדיום אנטימוניד)

**Experimental axiom:** magnitude of the electron g-factor in an InSb quantum well, `35 ± 4` (arXiv:2002.04088; published
error).
* `kane_within_error_bar`: the Kane formula, with the effective gap `0.305 eV` fixed by the measured mass `0.017 mₑ` of the
  same well (`gap_from_mass`), gives `|g*| = 35.0`, inside the bar;
* `free_and_bulk_excluded`: 2 (free electron) and the bulk formula value (gap 0.235 eV, about 49) lie outside.

Inputs: `E_P = 23.3 eV`, `Δ = 0.81 eV`, `E_g = 0.235 eV` (standard band-parameter tables).
Numbers: bulk mass, cut-off wavelengths, Boltzmann exponents, scattering time, Zeeman splitting.

Not checked: the k·p derivation of the two formulas; confinement is reduced to one effective gap, which is our
simplification; the figure's comparison for other materials.
* `two_band`: (√(a²+x) ) with a = E_g/2 solves the 2×2 secular equation; `density_check`, `carriers` (the product of the two prefactors, squared), `varshni`, `landau`, `well`, `contrast`: worked numbers. Varshni coefficients 0.32 meV/K and 170 K are standard-table values (from memory).
* `mobility_table`: scattering times of Si, GaAs, InAs and InSb from rounded table values (from memory).
-/

namespace WikiPhysics.IndiumAntimonide

open WikiPhysics

noncomputable section

axiom gW : ℝ
axiom gW_measured : (pm 35 4).mem gW

/-- `mₑ/m*` -/
def invMass (Eg : ℝ) : ℝ := 1 + 23.3 / 3 * (2 / Eg + 1 / (Eg + 0.81))
/-- `−g*` -/
def gAbs (Eg : ℝ) : ℝ := 2 * 23.3 / 3 * (0.81 / (Eg * (Eg + 0.81))) - 2

theorem bulk_mass : (74.5 : ℝ) < invMass 0.235 ∧ invMass 0.235 < (74.6 : ℝ) ∧
    (0.0134 : ℝ) < 1 / invMass 0.235 ∧ 1 / invMass 0.235 < (0.0135 : ℝ) := by
  unfold invMass; refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

theorem gap_from_mass : (0.0169 : ℝ) < 1 / invMass 0.305 ∧ 1 / invMass 0.305 < (0.0171 : ℝ) := by
  unfold invMass; constructor <;> norm_num

lemma g_well : (34.9 : ℝ) < gAbs 0.305 ∧ gAbs 0.305 < (35.1 : ℝ) := by
  unfold gAbs; constructor <;> norm_num

lemma g_bulk : (49 : ℝ) < gAbs 0.235 ∧ gAbs 0.235 < (49.5 : ℝ) := by
  unfold gAbs; constructor <;> norm_num

theorem kane_within_error_bar : (pm 35 4).mem (gAbs 0.305) := by
  obtain ⟨a, b⟩ := g_well
  constructor
  · show (35 : ℝ) - 4 ≤ gAbs 0.305
    linarith
  · show gAbs 0.305 ≤ (35 : ℝ) + 4
    linarith

theorem free_and_bulk_excluded : 2 < gW ∧ gW < gAbs 0.235 := by
  have h1 : (35 : ℝ) - 4 ≤ gW := gW_measured.1
  have h2 : gW ≤ (35 : ℝ) + 4 := gW_measured.2
  have h3 := g_bulk.1
  constructor <;> linarith

/-- cut-off wavelength in µm -/
theorem cutoff : (7.2 : ℝ) < 1.23984 / 0.17 ∧ 1.23984 / 0.17 < (7.3 : ℝ) ∧
    (5.3 : ℝ) < 1.23984 / 0.23 ∧ 1.23984 / 0.23 < (5.4 : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-- `E_g/2kT` -/
theorem exponents : (3.2 : ℝ) < 0.17 / (2 * 8.617333e-5 * 300) ∧ 0.17 / (2 * 8.617333e-5 * 300) < (3.3 : ℝ) ∧
    (16.6 : ℝ) < 0.23 / (2 * 8.617333e-5 * 80) ∧ 0.23 / (2 * 8.617333e-5 * 80) < (16.7 : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-- `τ = μ m*/e` in ps -/
theorem scattering_time : (0.61 : ℝ) < 7.8 * 0.014 * 9.1093837e-31 / 1.602176634e-19 * 1e12 ∧
    7.8 * 0.014 * 9.1093837e-31 / 1.602176634e-19 * 1e12 < (0.63 : ℝ) := by constructor <;> norm_num

/-- Zeeman splitting at 1 T for `|g| = 51`, in meV and in kelvin -/
theorem zeeman : (2.9 : ℝ) < 51 * 5.7883818e-2 ∧ 51 * 5.7883818e-2 < (3.0 : ℝ) ∧
    (34 : ℝ) < 51 * 5.7883818e-2 / 8.617333e-2 ∧ 51 * 5.7883818e-2 / 8.617333e-2 < (34.5 : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

theorem two_band (Eg P k : ℝ) : (Real.sqrt ((Eg / 2) ^ 2 + (P * k) ^ 2) - Eg / 2) * (Real.sqrt ((Eg / 2) ^ 2 + (P * k) ^ 2) + Eg / 2) =
    (P * k) ^ 2 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ (Eg / 2) ^ 2 + (P * k) ^ 2 by positivity)
  linear_combination h

theorem density_check : |(4 * 236.58 / (6.02214e23 * (6.479e-8) ^ 3) : ℝ) - 5.78| < 0.01 := by rw [abs_lt]; constructor <;> norm_num

/-- `(N_c N_v)²` with `N = 2.51·10¹⁹ m^{3/2}`, in units of 10¹⁷ cm⁻³: `N_c N_v` is about 29.5 -/
theorem carriers : (29 : ℝ) ^ 2 < (251 ^ 2) ^ 2 * (0.014 * 0.43) ^ 3 ∧ (251 ^ 2) ^ 2 * (0.014 * 0.43) ^ 3 < (30 : ℝ) ^ 2 := by
  constructor <;> norm_num

theorem varshni : |(0.235 - 3.2e-4 * 300 ^ 2 / (300 + 170) : ℝ) - 0.174| < 0.001 ∧ |(0.235 - 3.2e-4 * 80 ^ 2 / (80 + 170) : ℝ) - 0.227| < 0.001 := by
  constructor <;> (rw [abs_lt]; constructor <;> norm_num)

theorem landau : |(0.11577 / 0.0134 : ℝ) - 8.6| < 0.05 ∧ |(0.11577 / 0.0134 / 0.08617 : ℝ) - 100| < 1 := by
  constructor <;> (rw [abs_lt]; constructor <;> norm_num)

theorem well : |(0.376 / (0.015 * 20 ^ 2) : ℝ) - 0.063| < 0.001 := by rw [abs_lt]; constructor <;> norm_num

theorem contrast : |(14388 / (4 * 300 ^ 2) : ℝ) - 0.040| < 0.001 ∧ |(14388 / (10 * 300 ^ 2) : ℝ) - 0.016| < 0.001 := by
  constructor <;> (rw [abs_lt]; constructor <;> norm_num)

theorem hall_field : (7.8 * 5e-5 * 0.1 * 1e6 : ℝ) = 39 := by norm_num

theorem mobility_table : |(0.14 * 0.26 * 5.686 : ℝ) - 0.21| < 0.005 ∧ |(0.85 * 0.067 * 5.686 : ℝ) - 0.32| < 0.005 ∧
    |(4.0 * 0.023 * 5.686 : ℝ) - 0.52| < 0.005 ∧ |(7.8 * 0.014 * 5.686 : ℝ) - 0.62| < 0.005 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (rw [abs_lt]; constructor <;> norm_num)

end

end WikiPhysics.IndiumAntimonide
