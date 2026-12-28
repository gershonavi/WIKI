import WikiPhysics.Basic

/-!
# Gell-Mann matrices (מטריצות גל-מאן)

To stay with integers the imaginary matrices are written `λ₂ = −i a₂`, `λ₅ = −i a₅`, `λ₇ = −i a₇` with real antisymmetric `a`,
and `λ₈ = D/√3` with `D = diag(1, 1, −2)`. All matrix statements are then checked by computation:
* `comm_12`: `[λ₁, λ₂] = 2iλ₃`; `comm_45`: `[λ₄, λ₅] = i(λ₃ + D)`; `rotations`: `a₂, a₅, a₇` close;
* `casimir`: `Σ λ_a² = 16/3` (multiplied by 3); `fierz`: the completeness relation (multiplied by 3);
* `colour_factors`: −4/3, 1/6, 1/3, −2/3.
* `mass_formula`: `2(N + Ξ) = 3Λ + Σ` from the Gell-Mann–Okubo form.

Experiment (axiom): `omegaMass`, 1672.45 ± 0.29 MeV (Particle Data Group value).
`equal_spacing_outside_error_bar`: the equal-spacing prediction 2·1533.4 − 1384.6 = 1682.2 MeV misses the bar, by less than 1 %.
The other masses are rounded PDG values from memory.

Not checked: confinement, the derivation of the colour factor from gluon exchange.
-/

namespace WikiPhysics.GellMannMatrices

abbrev M := Matrix (Fin 3) (Fin 3) ℤ

def l1 : M := !![0, 1, 0; 1, 0, 0; 0, 0, 0]
def l3 : M := !![1, 0, 0; 0, -1, 0; 0, 0, 0]
def l4 : M := !![0, 0, 1; 0, 0, 0; 1, 0, 0]
def l6 : M := !![0, 0, 0; 0, 0, 1; 0, 1, 0]
def a2 : M := !![0, 1, 0; -1, 0, 0; 0, 0, 0]
def a5 : M := !![0, 0, 1; 0, 0, 0; -1, 0, 0]
def a7 : M := !![0, 0, 0; 0, 0, 1; 0, -1, 0]
def D : M := !![1, 0, 0; 0, 1, 0; 0, 0, -2]

/-- `[λ₁, −i a₂] = 2iλ₃`, i.e. `[λ₁, a₂] = −2λ₃` -/
theorem comm_12 : l1 * a2 - a2 * l1 = -(l3 + l3) := by decide
/-- `[λ₄, a₅] = −(λ₃ + D)` -/
theorem comm_45 : l4 * a5 - a5 * l4 = -(l3 + D) := by decide
theorem rotations : a2 * a5 - a5 * a2 = -a7 ∧ a5 * a7 - a7 * a5 = -a2 ∧ a7 * a2 - a2 * a7 = -a5 := by decide
/-- `λ₁³ = λ₁`, used for the finite rotation -/
theorem cube : l1 * l1 * l1 = l1 := by decide
theorem commuting : l3 * D = D * l3 := by decide

theorem casimir : 3 • (l1 * l1 + l3 * l3 + l4 * l4 + l6 * l6 - a2 * a2 - a5 * a5 - a7 * a7) + D * D
    = 16 • (1 : M) := by decide

theorem fierz : ∀ i j k l : Fin 3,
    3 * (l1 i j * l1 k l + l3 i j * l3 k l + l4 i j * l4 k l + l6 i j * l6 k l
      - a2 i j * a2 k l - a5 i j * a5 k l - a7 i j * a7 k l) + D i j * D k l
      = 6 * ((if i = l then 1 else 0) * (if j = k then 1 else 0))
        - 2 * ((if i = j then 1 else 0) * (if k = l then 1 else 0)) := by decide

noncomputable section

theorem colour_factors : (1 / 2 * (0 - 4 / 3 - 4 / 3) : ℝ) = -4 / 3 ∧ (1 / 2 * (3 - 4 / 3 - 4 / 3) : ℝ) = 1 / 6 ∧
    (1 / 2 * 1 - 1 / 6 : ℝ) = 1 / 3 ∧ (1 / 2 * (-1) - 1 / 6 : ℝ) = -2 / 3 := by norm_num

/-- `M(Y, I) = a + bY + c(I(I+1) − Y²/4)` -/
def mass (a b c Y I : ℝ) : ℝ := a + b * Y + c * (I * (I + 1) - Y ^ 2 / 4)

theorem mass_formula (a b c : ℝ) :
    2 * (mass a b c 1 (1 / 2) + mass a b c (-1) (1 / 2)) = 3 * mass a b c 0 0 + mass a b c 0 1 := by
  unfold mass; ring

theorem octet_numbers : (2 * (938.9 + 1318.3) : ℝ) = 4514.4 ∧ (3 * 1115.7 + 1193.2 : ℝ) = 4540.3 ∧
    (4540.3 - 4514.4 : ℝ) < 0.006 * 4540.3 := by norm_num

axiom omegaMass : ℝ
axiom omegaMass_bar : (pm 1672.45 0.29).mem omegaMass

theorem equal_spacing_outside_error_bar : omegaMass < 2 * 1533.4 - 1384.6 ∧
    2 * 1533.4 - 1384.6 < 1.01 * omegaMass := by
  have a : (1672.45 : ℝ) - 0.29 ≤ omegaMass := omegaMass_bar.1
  have b : omegaMass ≤ (1672.45 : ℝ) + 0.29 := omegaMass_bar.2
  constructor <;> linarith

end

end WikiPhysics.GellMannMatrices
