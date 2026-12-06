import WikiPhysics.Basic

/-!
# Rock magnetism — worked numbers
-/

namespace WikiPhysics.RockMagnetism

/-- Magnetite Fe₃O₄ as a Néel ferrimagnet: octahedral (B) sites hold Fe³⁺ (5 μ_B) and Fe²⁺ (4 μ_B),
tetrahedral (A) sites hold Fe³⁺ (5 μ_B) antiparallel. Net 4 μ_B per formula unit; if all were
parallel it would be 14. -/
theorem magnetite_net : (5 + 4 : ℤ) - 5 = 4 ∧ (5 + 4 + 5 : ℤ) = 14 := by norm_num

/-- Saturation magnetization from 4 μ_B per formula unit, 8 formula units per cubic cell of
edge 8.396 Å: between 5.01e5 and 5.02e5 A/m. -/
theorem magnetite_Ms : (5.01e5 : ℝ) < 4 * 9.274e-24 * 8 / (8.396e-10) ^ 3 ∧
    4 * 9.274e-24 * 8 / (8.396e-10) ^ 3 < (5.02e5 : ℝ) := by
  constructor <;> norm_num

/-- Néel blocking: K V / k_B T for magnetite (K = 1.35e4 J/m³) at 300 K and V = 7.77e-24 m³
(a 25 nm sphere) is ≈ 25.3, the value that gives τ = 100 s with τ₀ = 1 ns. -/
theorem blocking_ratio : (25.2 : ℝ) < 1.35e4 * 7.77e-24 / (1.380649e-23 * 300) ∧
    1.35e4 * 7.77e-24 / (1.380649e-23 * 300) < (25.4 : ℝ) := by
  constructor <;> norm_num

/-- Thellier palaeointensity: B_anc = B_lab × (NRM lost) / (pTRM gained) = 40 μT × 2.5/2.0 = 50 μT. -/
theorem thellier : (40 : ℝ) * (2.5 / 2.0) = 50 := by norm_num

/-- Curie–Weiss: χ = C/(T - θ) diverges as T → θ⁺; e.g. doubling T - θ halves χ. -/
theorem curie_weiss (C d : ℝ) : C / (2 * d) = (C / d) / 2 := by
  rw [div_div, mul_comm d 2]

/-- Measured moment of magnetite per formula unit at low temperature (in μ_B). -/
axiom mu_fu : ℝ
axiom mu_fu_measured : (pm 4.1 0.1).mem mu_fu

/-- Néel's ferrimagnetic (spin-only) value 4 μ_B lies inside the error bar. -/
theorem neel_within_error_bar : (pm 4.1 0.1).mem 4 := by constructor <;> norm_num

/-- A ferromagnetic arrangement (all 14 μ_B parallel) is excluded. -/
theorem ferro_excluded : ¬ (pm 4.1 0.1).mem 14 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

/-- Complete cancellation of the two sublattices (an antiferromagnet, 0) is excluded. -/
theorem antiferro_excluded : ¬ (pm 4.1 0.1).mem 0 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

end WikiPhysics.RockMagnetism
