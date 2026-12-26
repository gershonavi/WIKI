import WikiPhysics.Basic

/-!
# Buffer layer (שכבת חיץ)

No experimental axiom. Lattice constants (GaN 3.189 Å, sapphire effective 2.747 Å, Ge 5.658 Å,
Si 5.431 Å, InAs 6.058 Å, GaAs 5.653 Å), elastic constants (μ = 64 GPa, ν = 0.28) and thermal
expansion coefficients are input numbers.

Exact checks:
* lattice mismatch `f = (a_layer − a_sub)/a_sub`: GaN/sapphire between 16.0 and 16.2 %, Ge/Si
  between 4.17 and 4.19 %, InAs/GaAs between 7.16 and 7.17 %;
* isotropic biaxial strain with free surface: `σ_zz = 0` gives `ε_zz = −2ν/(1 − ν) ε_∥`;
* elastic energy per area `2μ(1+ν)/(1−ν) f² h` for f = 0.84 %, h = 12 nm: between 0.19 and 0.20 J/m²;
* thermal strain on cooling 1000 K for GaN on sapphire, `(α_GaN − α_sapphire) ΔT` with
  5.59 and 7.5 × 10⁻⁶ K⁻¹: −1.91 × 10⁻³ (compressive in GaN).
-/

namespace WikiPhysics.BufferLayer

theorem mismatch_gan :
    0.160 * 2.747 < (3.189 : ℝ) - 2.747 ∧ (3.189 : ℝ) - 2.747 < 0.162 * 2.747 := by
  constructor <;> norm_num

theorem mismatch_gesi :
    0.0417 * 5.431 < (5.658 : ℝ) - 5.431 ∧ (5.658 : ℝ) - 5.431 < 0.0419 * 5.431 := by
  constructor <;> norm_num

theorem mismatch_inas :
    0.0716 * 5.653 < (6.058 : ℝ) - 5.653 ∧ (6.058 : ℝ) - 5.653 < 0.0717 * 5.653 := by
  constructor <;> norm_num

theorem tetragonal (ν ε εzz : ℝ) (hν : 1 - ν ≠ 0)
    (h : ν * ε + ν * ε + (1 - ν) * εzz = 0) : εzz = -2 * ν / (1 - ν) * ε := by
  rw [show -2 * ν / (1 - ν) * ε = (-2 * ν * ε) / (1 - ν) by ring, eq_div_iff hν]
  linear_combination h

theorem strain_energy :
    0.19 < 2 * 64e9 * (1 + 0.28) / (1 - 0.28) * (0.0084 : ℝ) ^ 2 * 12e-9 ∧
      2 * 64e9 * (1 + 0.28) / (1 - 0.28) * (0.0084 : ℝ) ^ 2 * 12e-9 < 0.20 := by
  constructor <;> norm_num

theorem thermal_strain : ((5.59e-6 : ℝ) - 7.5e-6) * 1000 = -1.91e-3 := by norm_num

end WikiPhysics.BufferLayer
