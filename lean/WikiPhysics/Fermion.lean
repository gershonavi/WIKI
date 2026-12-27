import WikiPhysics.Basic

/-!
# Fermion — פרמיון

* `exchange_sign`: c² = 1 forces c = ±1; `pauli`: the antisymmetric combination of a state with itself vanishes, and it vanishes at
  coincident arguments.
* `counting`: two particles in three states: 9, 6 and 3 arrangements.
* `occupation`: e^{−x}/(1 + e^{−x}) = 1/(eˣ + 1), and `at_most_one`: it lies strictly between 0 and 1.
* `exchange_distance`: the numbers of the box example.
* `composite_sign`: (−1)^k for the atoms in the table.
* `copper_pressure`: (2/5) n E_F for copper with E_F = 7.04 eV as an input.

**Experimental axiom**: the rotation period of the neutron's interference pattern, 716.8 ± 3.8 degrees (Rauch et al. 1978,
published bar, entered from memory). `four_pi_within_error_bar`: 720° is inside the bar; `two_pi_excluded`: 360° is not.

**Not checked:** the Fermi energy of copper itself, the spin-statistics theorem, the bound from the Pauli-violation experiments, the Dyson–Lenard theorem.
-/

namespace WikiPhysics.Fermion

noncomputable section

theorem exchange_sign (c : ℂ) (h : c ^ 2 = 1) : c = 1 ∨ c = -1 := by
  have h2 : (c - 1) * (c + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp h2 with h3 | h3
  · left; linear_combination h3
  · right; linear_combination h3

/-- unnormalised antisymmetric two-particle state -/
def anti {X : Type*} (a b : X → ℂ) (x y : X) : ℂ := a x * b y - b x * a y

theorem anti_exchange {X : Type*} (a b : X → ℂ) (x y : X) : anti a b y x = -anti a b x y := by
  unfold anti; ring

theorem pauli {X : Type*} (a b : X → ℂ) (x y : X) : anti a a x y = 0 ∧ anti a b x x = 0 := by
  unfold anti; constructor <;> ring

theorem counting : (3 : ℕ) ^ 2 = 9 ∧ Nat.choose (3 + 2 - 1) 2 = 6 ∧ Nat.choose 3 2 = 3 := by decide

theorem occupation (x : ℝ) : Real.exp (-x) / (1 + Real.exp (-x)) = 1 / (Real.exp x + 1) := by
  have h : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  have h1 : 0 < Real.exp x := Real.exp_pos x
  have h2 : 0 < Real.exp (-x) := Real.exp_pos (-x)
  rw [div_eq_div_iff (by positivity) (by positivity)]
  linear_combination h

theorem at_most_one (x : ℝ) : 0 < 1 / (Real.exp x + 1) ∧ 1 / (Real.exp x + 1) < 1 := by
  have h1 : 0 < Real.exp x := Real.exp_pos x
  constructor
  · positivity
  · rw [div_lt_one (by positivity)]; linarith

theorem half_filling : 1 / (Real.exp 0 + 1) = 1 / 2 := by norm_num

theorem exchange_distance :
    |0.28267 + 0.32067 - 2 * 0.5 * 0.5 + 2 * 0.18013 ^ 2 - (0.1682 : ℝ)| < 1e-4 ∧
    |0.28267 + 0.32067 - 2 * 0.5 * 0.5 - 2 * 0.18013 ^ 2 - (0.0385 : ℝ)| < 1e-4 := by
  constructor <;> (rw [abs_lt]; constructor <;> norm_num)

theorem composite_sign : (-1 : ℤ) ^ 6 = 1 ∧ (-1 : ℤ) ^ 5 = -1 ∧ (-1 : ℤ) ^ 13 = -1 ∧ (-1 : ℤ) ^ (37 + 50 + 37) = 1 ∧
    (-1 : ℤ) ^ (19 + 21 + 19) = -1 := by norm_num

theorem copper_pressure : |0.4 * 8.49e28 * (7.04 * e) / 1e9 - 38.3| < 0.1 := by
  unfold e; rw [abs_lt]; constructor <;> norm_num

theorem spinor_rotation : Complex.exp (Real.pi * Complex.I) = -1 := Complex.exp_pi_mul_I

axiom period_neutron : ℝ
/-- degrees -/
axiom period_neutron_bar : (pm 716.8 3.8).mem period_neutron

theorem four_pi_within_error_bar : (pm 716.8 3.8).mem 720 := by constructor <;> norm_num [pm]

theorem two_pi_excluded : 360 < period_neutron := by
  obtain ⟨a, _⟩ := period_neutron_bar
  simp only [pm] at a
  linarith

end

end WikiPhysics.Fermion
