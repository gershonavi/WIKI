import WikiPhysics.Basic

/-!
# Quantum potential (פוטנציאל קוונטי)

* **Hydrogen ground state.** R = e^{−r/a}: ∇²R/R = 1/a² − 2/(ar). With ħ²/(m a) = k (Bohr radius),
  Q + V = −ħ²/(2ma²) for every r > 0: Q exactly cancels the Coulomb force; the Bohmian electron is at rest.
* **Particle in a box.** R = sin(πx/L): ∇²R/R = −(π/L)², so Q = ħ²π²/(2mL²) = E, constant.
  Electron in a 1 nm box: E between 0.375 and 0.377 eV.
* **Fisher information.** For a Gaussian of width σ, I = 1/σ² and ⟨Q⟩ = ħ²I/(8m) = (ħ/2σ)²/(2m):
  the mean quantum potential equals the kinetic energy of the minimum-uncertainty momentum spread.
* **Polar derivatives.** ∇²√ρ/√ρ = ½∇²ρ/ρ − ¼(∇ρ)²/ρ² (one dimension, pointwise algebra).
-/

namespace WikiPhysics.QuantumPotential

theorem hydrogen_static (ħ m a k r : ℝ) (hm : 0 < m) (ha : 0 < a) (hr : 0 < r) (hk : k = ħ ^ 2 / (m * a)) :
    -(ħ ^ 2 / (2 * m)) * (1 / a ^ 2 - 2 / (a * r)) - k / r = -(ħ ^ 2 / (2 * m * a ^ 2)) := by
  subst hk
  first | (field_simp; ring) | field_simp

theorem box_constant (ħ m L : ℝ) (hm : 0 < m) (hL : 0 < L) :
    -(ħ ^ 2 / (2 * m)) * (-(Real.pi / L) ^ 2) = ħ ^ 2 * Real.pi ^ 2 / (2 * m * L ^ 2) := by
  first | (field_simp; ring) | field_simp

theorem box_1nm : (0.375 : ℝ) < 1.054571817e-34 ^ 2 * 9.8696 / (2 * 9.1093837e-31 * (1e-9) ^ 2) / 1.602176634e-19 ∧
    1.054571817e-34 ^ 2 * 9.8697 / (2 * 9.1093837e-31 * (1e-9) ^ 2) / 1.602176634e-19 < (0.377 : ℝ) := by
  constructor <;> norm_num

theorem fisher_gaussian (ħ m σ : ℝ) (hm : 0 < m) (hσ : 0 < σ) :
    ħ ^ 2 / (8 * m) * (1 / σ ^ 2) = (ħ / (2 * σ)) ^ 2 / (2 * m) := by
  first | (field_simp; ring) | field_simp

/-- With R = √ρ, R' = ρ'/(2R) and R'' = ρ''/(2R) − ρ'²/(4R³); dividing by R gives the density form of Q. -/
theorem sqrt_density_form (R ρ1 ρ2 : ℝ) (hR : 0 < R) :
    (ρ2 / (2 * R) - ρ1 ^ 2 / (4 * R ^ 3)) / R = (1 / 2) * (ρ2 / R ^ 2) - (1 / 4) * (ρ1 ^ 2 / (R ^ 2) ^ 2) := by
  first | (field_simp; ring) | field_simp

end WikiPhysics.QuantumPotential
