import WikiPhysics.Basic

/-!
# Thermoacoustic refrigerator (מקרר תרמואקוסטי)

**No experimental axiom.** The article describes the mechanism and a design example;
it quotes no single measured number that the short-stack theory is supposed to reproduce
(real refrigerators are dominated by viscous and conduction losses that the ideal formula
leaves out). The file checks the algebra of the article:
* the critical gradient `T₁/ξ₁` reduces to `(γ-1) T k cot(kx)` once `c² = γ p/ρ`
  (the mean pressure is written as `p = ρ c²/γ`; `cos kx`, `sin kx` are reals `C`, `S`);
* the ratio of the short-stack heat flux to the absorbed acoustic work equals
  `T/(Δx ∇T_crit)`, and equals `Γ T/ΔT` when `ΔT = Γ Δx ∇T_crit` (COP = Γ · COP_Carnot);
* the numbers of the helium example: `T₁/ξ₁ ≈ 903 K/m`, `Q/Π ≈ 3.52 W/m`, `COP ≈ 11.1`.
-/

namespace WikiPhysics.ThermoacousticRefrigerator

/-- Critical gradient from the adiabatic temperature swing and the displacement. -/
theorem crit_gradient (γ T ρ c ω pA C S : ℝ) (hγ : γ ≠ 0) (hρ : ρ ≠ 0)
    (hc : c ≠ 0) (hω : ω ≠ 0) (hA : pA ≠ 0) (hS : S ≠ 0) :
    ((γ - 1) / γ * (T / (ρ * c ^ 2 / γ)) * (pA * C)) / ((pA * S / (ρ * c)) / ω)
      = (γ - 1) * T * (ω / c) * (C / S) := by
  first
  | (field_simp; ring)
  | field_simp

/-- COP of the ideal short stack: heat flux / work = T/(Δx ∇T_crit). -/
theorem cop_formula (δ p1 u1 G dx γ ω ρ c T : ℝ) (hδ : δ ≠ 0) (hp : p1 ≠ 0) (hu : u1 ≠ 0)
    (hG : 1 - G ≠ 0) (hx : dx ≠ 0) (hγ : γ - 1 ≠ 0) (hω : ω ≠ 0) (hρ : ρ ≠ 0) (hc : c ≠ 0)
    (hT : T ≠ 0) :
    (1/4 * δ * p1 * u1 * (1 - G)) / (1/4 * δ * dx * ((γ - 1) * ω * p1 ^ 2 / (ρ * c ^ 2)) * (1 - G))
      = T / (dx * ((γ - 1) * T * ω * p1 / (ρ * c ^ 2 * u1))) := by
  first
  | (field_simp; ring)
  | field_simp

/-- With ΔT = Γ Δx ∇T_crit, the COP is Γ T/ΔT. -/
theorem cop_gamma (T dx g G : ℝ) (hT : T ≠ 0) (hx : dx ≠ 0) (hg : g ≠ 0) (hG : G ≠ 0) :
    T / (dx * g) = G * (T / (G * dx * g)) := by
  first
  | (field_simp; ring)
  | field_simp

theorem example_gradient : (902:ℝ) < 3.1593 / 0.0034993 ∧ (3.1593:ℝ) / 0.0034993 < 904 := by
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

theorem example_heat_flux :
    (3.50:ℝ) < 1/4 * 1.2166e-4 * 26327 * 8.7948 * 0.5 ∧
    (1/4:ℝ) * 1.2166e-4 * 26327 * 8.7948 * 0.5 < 3.55 := by
  constructor <;> norm_num

theorem example_cop : (11.0:ℝ) < 0.5 * 300 / 13.54 ∧ (0.5:ℝ) * 300 / 13.54 < 11.2 := by
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

end WikiPhysics.ThermoacousticRefrigerator
