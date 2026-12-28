import Mathlib

/-!
# Boolean satisfiability problem — בעיית הספיקות

All statements about small formulas are checked by exhaustive evaluation.

* `friends`, `pigeons`: a satisfiable formula and the unsatisfiable one for 3 pigeons and 2 holes.
* `tseitin`, `split_clause`: three clauses for g ↔ a ∧ b; splitting a clause of four literals keeps satisfiability.
* `two_sat`, `xor_unsat`, `dpll_example`, `learned_clause`, `resolution`.
* `walk_probability`: q = 1/3 + (2/3)q² has the roots 1/2 and 1; `schoening_base`; `australia`: 21 variables and 34 clauses.
* `first_moment`: 2 (7/8)^{5.2} < 1, as 2⁵ (7/8)²⁶ < 1.

Pure mathematics; no experimental axiom. **Not checked:** the Cook–Levin theorem, Schaefer's theorem, the value 4.267 (a non-rigorous calculation from physics); the curves of the
figure are a numerical experiment of ours.
-/

namespace WikiPhysics.BooleanSatisfiability

theorem friends : ∃ a b g : Bool, ((!a || b) && (a || g) && (!b || !g)) = true := by decide

theorem pigeons : ∀ a1 a2 b1 b2 c1 c2 : Bool,
    ((a1 || a2) && (b1 || b2) && (c1 || c2) && (!a1 || !b1) && (!a1 || !c1) && (!b1 || !c1) && (!a2 || !b2) && (!a2 || !c2) && (!b2 || !c2)) = false := by
  decide

theorem tseitin : ∀ a b g : Bool, ((!g || a) && (!g || b) && (g || !a || !b)) = (g == (a && b)) := by decide

theorem split_clause : ∀ a b c d : Bool, (a || b || c || d) = true ↔ ∃ t : Bool, ((a || b || t) && (!t || c || d)) = true := by decide

theorem two_sat : (∀ x y : Bool, ((x || y) && (!x || y) && (x || !y) && (!x || !y)) = false) ∧
    ((true || true) && (!true || true) && (true || !true)) = true := by decide

theorem xor_unsat : ∀ x y z : ZMod 2, ¬ (x + y = 1 ∧ y + z = 1 ∧ x + z = 1) := by decide

/-- the only solution of the DPLL example -/
theorem dpll_example : ∀ a b c d : Bool, ((a || b) && (!a || c) && (!b || c) && (!c || d) && (!c || !d || !a)) = true ↔
    (a, b, c, d) = (false, true, true, true) := by decide

theorem learned_clause : ∀ a b c d : Bool, ((a || b) && (!a || c) && (!b || c) && (!c || d) && (!c || !d || !a)) = true → a = false := by decide

theorem resolution (A B x : Prop) (h1 : A ∨ x) (h2 : B ∨ ¬x) : A ∨ B := by tauto

theorem walk_probability (q : ℚ) : q = 1 / 3 + 2 / 3 * q ^ 2 ↔ q = 1 / 2 ∨ q = 1 := by
  constructor
  · intro h
    have h1 : (q - 1 / 2) * (q - 1) = 0 := by linear_combination -(3 / 2 : ℚ) * h
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rintro (h | h) <;> rw [h] <;> norm_num

theorem schoening_base : (1 / 2 * 1 + 1 / 2 * (1 / 2) : ℚ) = 3 / 4 := by norm_num

theorem australia : 7 * 3 = 21 ∧ 7 + 9 * 3 = 34 := by norm_num

theorem first_moment : (2 : ℚ) ^ 5 * (7 / 8) ^ 26 < 1 := by norm_num

theorem random_clause : (Finset.univ.filter fun p : Bool × Bool × Bool => (p.1 || p.2.1 || p.2.2) = true).card = 7 := by decide

end WikiPhysics.BooleanSatisfiability
