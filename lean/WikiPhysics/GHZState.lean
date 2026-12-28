import WikiPhysics.Basic

/-!
# GHZ state (מצב GHZ)

Checks of the derivations and worked numbers in the article.

Exact statements (three qubits, amplitudes as functions of three bits):
* `xxx`, `xyy`, `yxy`, `yyx`: the unnormalised state `|000⟩ + |111⟩` is an eigenvector of `XXX` with eigenvalue `+1`
  and of `XYY`, `YXY`, `YYX` with eigenvalue `-1`; `circuit`: the Hadamard and two CNOT gates produce it;
* `no_assignment`: no values `±1` for the six local quantities reproduce the four results;
* `mermin_local`: for every such assignment `|x₁x₂x₃ - x₁y₂y₃ - y₁x₂y₃ - y₁y₂x₃| ≤ 2`;
* `three_of_four`: an assignment can satisfy three of the four relations;
* `biseparable`: `|a₀a₁φ₀φ₁| ≤ 1/4` for normalised amplitudes, which gives `|M| ≤ 2` for a product of one qubit and a pair.

Experiment (one axiom):
* `M_exp` with `M_exp_bar`: Mermin combination measured with three photons, `3.4113 ± 0.0054` (arXiv:0809.2588; the bar is
  **published**, one standard deviation).
* `local_outside_error_bar`: the local bound 2 is excluded; `quantum_bound_respected`: the value is below 4.
  The experiment does not reach the ideal value 4, so there is no `within_error_bar` theorem for the ideal state.

Not checked here: the operator identity `M = 8 Re ρ₀₀₀,₁₁₁`, the N-qubit scaling, the statements about conversion between
GHZ and W states.
-/

namespace WikiPhysics.GHZState

noncomputable section

/-- a three-qubit vector: the amplitude of every bit string. -/
abbrev Q3 := Bool → Bool → Bool → ℂ

/-- entry `(a, !a)` of Pauli `Y`: `-i` in row 0 and `i` in row 1. -/
def yc (a : Bool) : ℂ := if a then Complex.I else -Complex.I

def ghz : Q3 := fun a b c => if a = b ∧ b = c then 1 else 0

def X1 (v : Q3) : Q3 := fun a b c => v (!a) b c
def X2 (v : Q3) : Q3 := fun a b c => v a (!b) c
def X3 (v : Q3) : Q3 := fun a b c => v a b (!c)
def Y1 (v : Q3) : Q3 := fun a b c => yc a * v (!a) b c
def Y2 (v : Q3) : Q3 := fun a b c => yc b * v a (!b) c
def Y3 (v : Q3) : Q3 := fun a b c => yc c * v a b (!c)

theorem xxx (a b c : Bool) : X1 (X2 (X3 ghz)) a b c = ghz a b c := by
  cases a <;> cases b <;> cases c <;> simp [X1, X2, X3, ghz]

theorem xyy (a b c : Bool) : X1 (Y2 (Y3 ghz)) a b c = -ghz a b c := by
  cases a <;> cases b <;> cases c <;> simp [X1, Y2, Y3, ghz, yc]

theorem yxy (a b c : Bool) : Y1 (X2 (Y3 ghz)) a b c = -ghz a b c := by
  cases a <;> cases b <;> cases c <;> simp [Y1, X2, Y3, ghz, yc]

theorem yyx (a b c : Bool) : Y1 (Y2 (X3 ghz)) a b c = -ghz a b c := by
  cases a <;> cases b <;> cases c <;> simp [Y1, Y2, X3, ghz, yc]

/-- `|000⟩`, then an (unnormalised) Hadamard gate on qubit 1, then CNOT 1→2 and CNOT 2→3. -/
def zero3 : Q3 := fun a b c => if a = false ∧ b = false ∧ c = false then 1 else 0
def H1 (v : Q3) : Q3 := fun a b c => v false b c + (if a then -1 else 1) * v true b c
def C12 (v : Q3) : Q3 := fun a b c => v a (xor b a) c
def C23 (v : Q3) : Q3 := fun a b c => v a b (xor c b)

theorem circuit (a b c : Bool) : C23 (C12 (H1 zero3)) a b c = ghz a b c := by
  cases a <;> cases b <;> cases c <;> simp [C23, C12, H1, zero3, ghz]

/-! ## No local assignment -/

theorem no_assignment (x₁ x₂ x₃ y₁ y₂ y₃ : ℤ) (h1 : y₁ ^ 2 = 1) (h2 : y₂ ^ 2 = 1) (h3 : y₃ ^ 2 = 1)
    (a : x₁ * y₂ * y₃ = -1) (b : y₁ * x₂ * y₃ = -1) (c : y₁ * y₂ * x₃ = -1) : x₁ * x₂ * x₃ = -1 := by
  have e : (x₁ * y₂ * y₃) * (y₁ * x₂ * y₃) * (y₁ * y₂ * x₃) = x₁ * x₂ * x₃ * (y₁ ^ 2 * y₂ ^ 2 * y₃ ^ 2) := by ring
  rw [a, b, c, h1, h2, h3] at e
  linarith

def sg (b : Bool) : ℤ := if b then -1 else 1

theorem mermin_local : ∀ x₁ x₂ x₃ y₁ y₂ y₃ : Bool,
    |sg x₁ * sg x₂ * sg x₃ - sg x₁ * sg y₂ * sg y₃ - sg y₁ * sg x₂ * sg y₃ - sg y₁ * sg y₂ * sg x₃| ≤ 2 := by
  decide

/-- the three relations with two `y` can hold together (then the fourth fails, by `no_assignment`). -/
theorem three_of_four : ∃ x₁ x₂ x₃ y₁ y₂ y₃ : Bool,
    sg x₁ * sg y₂ * sg y₃ = -1 ∧ sg y₁ * sg x₂ * sg y₃ = -1 ∧ sg y₁ * sg y₂ * sg x₃ = -1 := by
  decide

theorem biseparable (a₀ a₁ p₀ p₁ : ℝ) (ha : a₀ ^ 2 + a₁ ^ 2 = 1) (hp : p₀ ^ 2 + p₁ ^ 2 ≤ 1) :
    8 * |a₀ * a₁ * (p₀ * p₁)| ≤ 2 := by
  have h1 : |a₀ * a₁| ≤ 1 / 2 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (a₀ + a₁), sq_nonneg (a₀ - a₁)]
  have h2 : |p₀ * p₁| ≤ 1 / 2 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (p₀ + p₁), sq_nonneg (p₀ - p₁)]
  rw [abs_mul]
  have h3 := mul_le_mul h1 h2 (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  linarith

/-! ## Numbers and experiment -/

/-- error rate `e` in every setting: `M = 4(1 - 2e)`; 15% gives 2.8, and the local bound is reached at 25%. -/
theorem error_rate : (4 * (1 - 2 * 0.15) : ℝ) = 2.8 ∧ (4 * (1 - 2 * 0.25) : ℝ) = 2 := by norm_num

axiom M_exp : ℝ
axiom M_exp_bar : (pm 3.4113 0.0054).mem M_exp

theorem local_outside_error_bar : 2 < M_exp := by
  have h : (3.4113 - 0.0054 : ℝ) ≤ M_exp := M_exp_bar.1
  linarith

theorem quantum_bound_respected : M_exp < 4 := by
  have h : M_exp ≤ (3.4113 + 0.0054 : ℝ) := M_exp_bar.2
  linarith

theorem sigmas : (261 : ℝ) < (3.4113 - 2) / 0.0054 ∧ ((3.4113 - 2) / 0.0054 : ℝ) < (262 : ℝ) := by norm_num

end

end WikiPhysics.GHZState
