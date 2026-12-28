import WikiPhysics.Basic

/-!
# False vacuum (ואקום כוזב)

* `E`, `B`: energy of a three-dimensional bubble and action of the four-dimensional one (thin wall, ε the gain, s the tension);
* `E_deriv`, `B_deriv`, `E_critical`, `B_critical`: the derivatives vanish at `2s/ε` and `3s/ε`;
  `barrier`: `E = 16πs³/(3ε²)`; `action`: `B = 27π²s⁴/(2ε³)`; `born_at_rest`: `E(3s/ε) = 0`; `halving`: factor 8;
* `lee_wick`: with `u = r² + R²` and `A² = 8R²/l` the function `A/u` solves `φ'' + 3φ'/r = −l φ³`
  (the two derivatives are written out);
* `higgs_exponent`: `8π²/(3·0.013)` lies between 2024 and 2026.

Input (axiom): `life`, the lifetime of the Standard Model vacuum in years, above 10⁵⁸ at 95 % confidence
(arXiv:1707.08124). This is a computed bound that rests on measured masses, not a direct measurement.
`longer_than_the_universe`: it exceeds 1.4·10¹⁰ years by more than 10⁴⁷.

Not checked: the continuation to imaginary time, the running of λ, gravity.
-/

namespace WikiPhysics.FalseVacuum

noncomputable section

open Real

def E (ε s R : ℝ) : ℝ := -(4 / 3 * π * R ^ 3 * ε) + 4 * π * R ^ 2 * s
def B (ε s R : ℝ) : ℝ := -(π ^ 2 / 2 * R ^ 4 * ε) + 2 * π ^ 2 * R ^ 3 * s

theorem E_deriv (ε s R : ℝ) : HasDerivAt (E ε s) (-(4 * π * R ^ 2 * ε) + 8 * π * R * s) R := by
  have h1 := (((hasDerivAt_pow 3 R).const_mul (4 / 3 * π)).mul_const ε).neg
  have h2 := ((hasDerivAt_pow 2 R).const_mul (4 * π)).mul_const s
  have h := h1.add h2
  unfold E
  convert h using 1
  norm_num
  ring

theorem B_deriv (ε s R : ℝ) : HasDerivAt (B ε s) (-(2 * π ^ 2 * R ^ 3 * ε) + 6 * π ^ 2 * R ^ 2 * s) R := by
  have h1 := (((hasDerivAt_pow 4 R).const_mul (π ^ 2 / 2)).mul_const ε).neg
  have h2 := ((hasDerivAt_pow 3 R).const_mul (2 * π ^ 2)).mul_const s
  have h := h1.add h2
  unfold B
  convert h using 1
  norm_num
  ring

theorem E_critical (ε s : ℝ) (h : ε ≠ 0) :
    -(4 * π * (2 * s / ε) ^ 2 * ε) + 8 * π * (2 * s / ε) * s = 0 := by
  field_simp
  ring

theorem B_critical (ε s : ℝ) (h : ε ≠ 0) :
    -(2 * π ^ 2 * (3 * s / ε) ^ 3 * ε) + 6 * π ^ 2 * (3 * s / ε) ^ 2 * s = 0 := by
  field_simp
  ring

theorem barrier (ε s : ℝ) (h : ε ≠ 0) : E ε s (2 * s / ε) = 16 * π * s ^ 3 / (3 * ε ^ 2) := by
  unfold E
  field_simp
  ring

theorem born_at_rest (ε s : ℝ) (h : ε ≠ 0) : E ε s (3 * s / ε) = 0 := by
  unfold E
  field_simp
  ring

theorem action (ε s : ℝ) (h : ε ≠ 0) : B ε s (3 * s / ε) = 27 * π ^ 2 * s ^ 4 / (2 * ε ^ 3) := by
  unfold B
  field_simp
  ring

theorem halving (ε s : ℝ) (h : ε ≠ 0) :
    27 * π ^ 2 * s ^ 4 / (2 * (ε / 2) ^ 3) = 8 * (27 * π ^ 2 * s ^ 4 / (2 * ε ^ 3)) := by
  field_simp
  try ring

/-- wall speed when the bubble has grown tenfold, squared, in units of c² -/
theorem wall_speed : (0.99 : ℝ) ^ 2 < 1 - 0.01 ∧ (1 - 0.01 : ℝ) < 0.995 ^ 2 := by constructor <;> norm_num

theorem lee_wick (A l r R u : ℝ) (hu : u = r ^ 2 + R ^ 2) (hA : l * A ^ 2 = 8 * R ^ 2) :
    (-(2 * A) * u + 8 * A * r ^ 2) + 3 * (-(2 * A) * u) = -(l * A ^ 3) := by
  have e : l * A ^ 3 = A * (l * A ^ 2) := by ring
  rw [e, hA, hu]; ring

theorem higgs_exponent : (2024 : ℝ) < 8 * π ^ 2 / (3 * 0.013) ∧ 8 * π ^ 2 / (3 * 0.013) < 2026 := by
  have a := Real.pi_gt_d4
  have b := Real.pi_lt_d4
  have s1 : (9.869 : ℝ) < π ^ 2 := by nlinarith
  have s2 : π ^ 2 < (9.870 : ℝ) := by nlinarith
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num; linarith
  · rw [div_lt_iff₀ (by norm_num)]; norm_num; linarith

axiom life : ℝ
axiom life_bound : (10 : ℝ) ^ 58 < life

theorem longer_than_the_universe : (10 : ℝ) ^ 47 * 1.4e10 < life := by
  refine lt_trans ?_ life_bound
  norm_num

end

end WikiPhysics.FalseVacuum
