import WikiPhysics.Basic

/-!
# Deformation potential (פוטנציאל דפורמציה)

No experimental axiom. Deformation potentials and elastic constants (GaAs: a = −8.3 eV,
B = 75.5 GPa; Si: Ξ_u = 9.16 eV, C₁₁ = 165.7 GPa, C₁₂ = 63.9 GPa; Si–Ge mismatch 4.2 %) are
input numbers.

Exact checks:
* hydrostatic pressure: `ΔV/V = −P/B`, so `ΔE_g = a ΔV/V = −a P/B`; for GaAs `−a/B` is between
  0.109 and 0.110 eV/GPa;
* biaxial strain on (001): `ε_zz = −2(C₁₂/C₁₁) ε_∥`, and the Δ-valley splitting
  `Ξ_u(ε_∥ − ε_zz) = Ξ_u ε_∥ (1 + 2C₁₂/C₁₁)`; for Si on Si₀.₈Ge₀.₂ (ε_∥ = 0.0084) between
  0.136 and 0.137 eV;
* Bardeen–Shockley mobility scales as `T^{-3/2}`: `μ(77 K)/μ(300 K) = (300/77)^{3/2}`,
  between 7.68 and 7.70; and as `Ξ^{-2}`: doubling Ξ divides μ by 4.
-/

namespace WikiPhysics.DeformationPotential

open Real

theorem hydrostatic (a P B : ℝ) (hB : B ≠ 0) : a * (-P / B) = -a / B * P := by ring

theorem gaas_pressure_coefficient : 0.109 < -(-8.3 : ℝ) / 75.5 ∧ -(-8.3 : ℝ) / 75.5 < 0.110 := by
  constructor <;> norm_num

theorem biaxial_splitting (Ξ ε C11 C12 : ℝ) :
    Ξ * (ε - (-2 * (C12 / C11) * ε)) = Ξ * ε * (1 + 2 * (C12 / C11)) := by ring

theorem strained_si :
    0.136 < (9.16 : ℝ) * 0.0084 * (1 + 2 * (63.9 / 165.7)) ∧
      (9.16 : ℝ) * 0.0084 * (1 + 2 * (63.9 / 165.7)) < 0.137 := by
  constructor <;> norm_num

theorem mobility_ratio :
    7.68 < (300 / 77 : ℝ) * Real.sqrt (300 / 77) ∧ (300 / 77 : ℝ) * Real.sqrt (300 / 77) < 7.70 := by
  have s1 : (1.9738 : ℝ) < Real.sqrt (300 / 77) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have s2 : Real.sqrt (300 / 77) < (1.9739 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> nlinarith

theorem xi_scaling (C Ξ : ℝ) (hΞ : Ξ ≠ 0) : C / (2 * Ξ) ^ 2 = C / Ξ ^ 2 / 4 := by
  field_simp <;> ring

end WikiPhysics.DeformationPotential
