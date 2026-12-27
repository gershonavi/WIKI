import Mathlib

/-!
# P vs NP course, part B: checks of the worked examples on SAT and UNSAT

Pure mathematics, no axioms added. The file checks the small formulas of units 5-11 by exhaustive
evaluation, the resolution rule, the pigeonhole principle, and the arithmetic behind the
primality certificate and the first-moment bound. It does not check Haken's lower bound, and it
says nothing about whether P = NP or NP = coNP; both are open.
-/

namespace PvsNPSat

/-! ## Unit 5: a small CNF and Tseitin clauses -/

/-- F = (x1 or x2)(not x1 or x3)(not x2 or not x3)(not x3 or x4) -/
def F (x1 x2 x3 x4 : Bool) : Bool :=
  (x1 || x2) && (!x1 || x3) && (!x2 || !x3) && (!x3 || x4)

/-- the satisfying assignments of F are 0100, 0101 and 1011 -/
theorem F_solutions : ∀ x1 x2 x3 x4 : Bool, F x1 x2 x3 x4 = true ↔
    ((x1, x2, x3, x4) = (false, true, false, false) ∨
     (x1, x2, x3, x4) = (false, true, false, true) ∨
     (x1, x2, x3, x4) = (true, false, true, true)) := by
  decide

theorem tseitin_and : ∀ a b g : Bool,
    ((a || !g) && (b || !g) && (!a || !b || g)) = (g == (a && b)) := by decide

theorem tseitin_or : ∀ a b g : Bool,
    ((!a || g) && (!b || g) && (a || b || !g)) = (g == (a || b)) := by decide

theorem tseitin_xor : ∀ a b g : Bool,
    ((!a || !b || !g) && (a || b || !g) && (a || !b || g) && (!a || b || g)) = (g == xor a b) := by
  decide

/-- splitting a clause of five literals into a chain of three clauses -/
theorem split_clause : ∀ a b c d e : Bool,
    (a || b || c || d || e) = true ↔
      ∃ z1 z2 : Bool, ((a || b || z1) && (!z1 || c || z2) && (!z2 || d || e)) = true := by
  decide

/-! ## Unit 6: Pratt certificate of 97 -/

theorem pratt_97 : 5 ^ 96 % 97 = 1 ∧ 5 ^ 48 % 97 ≠ 1 ∧ 5 ^ 32 % 97 ≠ 1 := by norm_num

theorem prime_97 : Nat.Prime 97 := by norm_num
theorem prime_8243 : Nat.Prime 8243 := by norm_num
theorem factor_8633 : 8633 = 89 * 97 := by norm_num

/-! ## Unit 7: a cutting-planes step -/

/-- from the three pairwise constraints of one hole to "at most one pigeon" -/
theorem cutting_plane_step (a b c : ℤ) (h1 : a + b ≤ 1) (h2 : a + c ≤ 1) (h3 : b + c ≤ 1) :
    a + b + c ≤ 1 := by
  omega

/-! ## Unit 8: resolution -/

/-- soundness of the resolution rule -/
theorem resolution_sound (A B x : Prop) (h1 : A ∨ x) (h2 : B ∨ ¬x) : A ∨ B := by
  tauto

/-- G = F with (x1 or not x2) and (not x1 or not x4): unsatisfiable -/
theorem G_unsat : ∀ x1 x2 x3 x4 : Bool,
    (F x1 x2 x3 x4 && (x1 || !x2) && (!x1 || !x4)) = false := by
  decide

/-- the pigeonhole principle: no injection from n+1 pigeons to n holes -/
theorem pigeonhole (n : ℕ) (f : Fin (n + 1) → Fin n) : ¬ Function.Injective f := by
  intro h
  have := Fintype.card_le_of_injective f h
  simp at this

/-- numbers used at the end of the proof of Haken's bound: with 0.329 n pigeons removed there
remains a clause of width more than n^2/10 -/
theorem haken_constant : (1 : ℚ) / 10 < 2 / 9 * (1 - 329 / 1000) ^ 2 := by norm_num

/-! ## Unit 10: the DPLL / CDCL example -/

def K (x1 x2 x3 x4 x5 x6 : Bool) : Bool :=
  (x1 || x2) && (x2 || x3) && (!x1 || !x4 || x5) && (!x1 || x4 || x6) &&
  (!x1 || !x5 || x6) && (!x1 || x4 || !x6) && (!x1 || !x5 || !x6)

/-- both learned clauses follow from the formula -/
theorem learned_clauses : ∀ x1 x2 x3 x4 x5 x6 : Bool, K x1 x2 x3 x4 x5 x6 = true →
    (!x1 || !x5) = true ∧ x1 = false := by
  decide

theorem K_sat : K false true false false false false = true := by decide

/-! ## Unit 11: the first-moment bound for random 3-SAT -/

/-- the constant ln 2 / ln (8/7) lies strictly between 5.1875 and 5.2, written without logarithms:
2 * (7/8)^c is above 1 at c = 83/16 and below 1 at c = 26/5 -/
theorem first_moment_constant :
    8 ^ 83 < 2 ^ 16 * 7 ^ 83 ∧ 2 ^ 5 * 7 ^ 26 < 8 ^ 26 := by norm_num

end PvsNPSat
