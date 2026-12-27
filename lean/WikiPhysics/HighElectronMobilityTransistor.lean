import Mathlib

/-!
# High-electron-mobility transistor — טרנזיסטור בעל ניידות אלקטרונים גבוהה

* `confinement`: the offset 0.228 eV is more than 8 times 0.026 eV.
* `well_stationary`: the derivative of A/(2z²) + B z vanishes when z³ = A/B.
* `well_width`: z₀ with z₀³ = ħ²/(m* e F) lies between 5.4 and 5.5 nm.
* `cutoff_ratio`: g_m/C_G = v/L; permittivity, thickness and width cancel.
* `cutoff_100nm`: v/(2πL) for v = 2e5 m/s and L = 100 nm is between 318 and 319 GHz.
* `depletion_mode`, `enhancement_mode`: threshold voltages −0.35 V (35 nm) and +0.10 V (25 nm).
* `gan_polarisation_charge`, `gan_sheet_density`: 0.0222 C/m² and 1.18e17 m⁻².

No experimental axiom: material constants (band offset, permittivities, effective mass, polarisation
polynomials) are rounded textbook inputs, and real devices add parasitics that the formulas omit.
-/

namespace WikiPhysics.HighElectronMobilityTransistor

noncomputable section

open Real

theorem band_offset : (0.6 : ℝ) * (1.80 - 1.42) = 0.228 := by norm_num

theorem confinement : (8 : ℝ) * 0.026 < 0.228 := by norm_num

/-- the derivative of A/(2z²) + B z is −A/z³ + B, which vanishes when z³ = A/B -/
theorem well_stationary (A B z : ℝ) (hB : B ≠ 0) (hz : z ≠ 0) (h : z ^ 3 = A / B) :
    -A / z ^ 3 + B = 0 := by
  have hz3 : z ^ 3 ≠ 0 := pow_ne_zero 3 hz
  have hA : A = z ^ 3 * B := by rw [h]; field_simp
  rw [hA, neg_div, mul_comm, mul_div_assoc, div_self hz3]
  ring

/-- interface field in V/m for n_s = 5e15 m⁻² and ε = 12.9 ε₀ -/
def Fs : ℝ := 1.602177e-19 * 5e15 / (12.9 * 8.854188e-12)

theorem field_bounds : (7.01e6 : ℝ) < Fs ∧ Fs < (7.02e6 : ℝ) := by
  unfold Fs; constructor <;> norm_num

/-- ħ²/(m* e F) in m³ -/
def z3 : ℝ := 1.054572e-34 ^ 2 / (0.067 * 9.10938e-31 * (1.602177e-19 * Fs))

theorem well_width : (5.4e-9 : ℝ) ^ 3 < z3 ∧ z3 < (5.5e-9 : ℝ) ^ 3 := by
  unfold z3 Fs; constructor <;> norm_num

theorem cutoff_ratio (eps d v W L : ℝ) (h1 : eps ≠ 0) (h2 : d ≠ 0) (h3 : W ≠ 0) (h4 : L ≠ 0) :
    (eps / d * v * W) / (eps / d * W * L) = v / L := by
  first | (field_simp; ring) | field_simp

theorem cutoff_100nm : (318e9 : ℝ) < 2e5 / (2 * π * 1e-7) ∧ 2e5 / (2 * π * 1e-7) < (319e9 : ℝ) := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have h0 : (0 : ℝ) < 2 * π * 1e-7 := by positivity
  constructor
  · rw [lt_div_iff₀ h0]; linarith
  · rw [div_lt_iff₀ h0]; linarith

/-- threshold voltage: barrier − offset − e N d²/(2ε), with N = 1e24 m⁻³ and ε = 12 ε₀ -/
def VT (d : ℝ) : ℝ := 0.80 - 0.23 - 1.602177e-19 * 1e24 * d ^ 2 / (2 * (12 * 8.854188e-12))

theorem depletion_mode : (-0.36 : ℝ) < VT 35e-9 ∧ VT 35e-9 < (-0.35 : ℝ) := by
  unfold VT; constructor <;> norm_num

theorem enhancement_mode : (0.09 : ℝ) < VT 25e-9 ∧ VT 25e-9 < (0.10 : ℝ) := by
  unfold VT; constructor <;> norm_num

theorem indium_mismatch : (0.014 : ℝ) < (0.2 * 6.058 + 0.8 * 5.653 - 5.653) / 5.653 ∧
    (0.2 * 6.058 + 0.8 * 5.653 - 5.653) / 5.653 < (0.015 : ℝ) := by constructor <;> norm_num

def Psp (x : ℝ) : ℝ := -0.090 * x - 0.034 * (1 - x) + 0.021 * x * (1 - x)
def Ppe (x : ℝ) : ℝ := -0.0525 * x + 0.0282 * x * (1 - x)

theorem gan_polarisation_charge :
    (0.0222 : ℝ) < Psp 0 - (Psp 0.3 + Ppe 0.3) ∧ Psp 0 - (Psp 0.3 + Ppe 0.3) < (0.0223 : ℝ) := by
  unfold Psp Ppe; constructor <;> norm_num

theorem gan_sheet_density :
    (1.17e17 : ℝ) < (Psp 0 - (Psp 0.3 + Ppe 0.3)) / 1.602177e-19 -
        9.35 * 8.854188e-12 * 1.0 / (1.602177e-19 * 25e-9) ∧
      (Psp 0 - (Psp 0.3 + Ppe 0.3)) / 1.602177e-19 -
        9.35 * 8.854188e-12 * 1.0 / (1.602177e-19 * 25e-9) < (1.19e17 : ℝ) := by
  unfold Psp Ppe; constructor <;> norm_num

end

end WikiPhysics.HighElectronMobilityTransistor
