import Mathlib

/-!
# Diophantine equations — משוואה דיופנטית

* `linear_solvable`, `linear_general`: a x + b y = c has a solution iff gcd(a, b) ∣ c; the difference of two solutions when a u + b v = 1.
* `books`: the solutions of 7x + 5y = 100 in natural numbers; `hundred_fowls`.
* `mod_five`, `cubes_mod_nine`: congruence obstructions; `three_cubes_mod_nine`.
* `factoring`: x y = 2x + 3y is (x − 3)(y − 2) = 6, and `factoring_solutions`: exactly eight solutions.
* `circle_param`, `triples`; `fermat_four`: x⁴ + y⁴ = z² has no solution with x, y ≠ 0 (Mathlib).
* `pell_small`, `pell_61`; `chord`: the third point of the line y = x + 5 on y² = x³ + 17; `points_17`.
* `elkies_frye`, `taxicab`, `forty_two`, `ramanujan_nagell`.

Pure mathematics, so there is no experimental axiom. **Not proved here:** that the list for y² = x³ + 17 is complete, Faltings' theorem,
Mihăilescu's theorem, the undecidability theorem, and the minimality of the solution for D = 61.
-/

namespace WikiPhysics.DiophantineEquationBasics

theorem linear_solvable (a b c : ℤ) : (∃ x y : ℤ, a * x + b * y = c) ↔ (Int.gcd a b : ℤ) ∣ c := by
  constructor
  · rintro ⟨x, y, h⟩
    rw [← h]
    exact dvd_add (Dvd.dvd.mul_right (Int.gcd_dvd_left ..) x) (Dvd.dvd.mul_right (Int.gcd_dvd_right ..) y)
  · rintro ⟨k, hk⟩
    refine ⟨Int.gcdA a b * k, Int.gcdB a b * k, ?_⟩
    have h := Int.gcd_eq_gcd_ab a b
    rw [hk, h]; ring

/-- if a u + b v = 1, any solution of the homogeneous equation is (b t, −a t) -/
theorem linear_general (a b u v X Y : ℤ) (h : a * u + b * v = 1) (h0 : a * X + b * Y = 0) :
    ∃ t : ℤ, X = b * t ∧ Y = -(a * t) := by
  refine ⟨v * X - u * Y, ?_, ?_⟩
  · linear_combination (-X) * h + u * h0
  · linear_combination (-Y) * h + v * h0

theorem books (x y : ℕ) : 7 * x + 5 * y = 100 ↔ (x = 0 ∧ y = 20) ∨ (x = 5 ∧ y = 13) ∨ (x = 10 ∧ y = 6) := by
  constructor
  · intro h
    have hx : x ≤ 14 := by omega
    interval_cases x <;> omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

theorem hundred_fowls (x y z : ℕ) (h1 : x + y + z = 100) (h2 : 15 * x + 9 * y + z = 300) :
    (x = 0 ∧ y = 25 ∧ z = 75) ∨ (x = 4 ∧ y = 18 ∧ z = 78) ∨ (x = 8 ∧ y = 11 ∧ z = 81) ∨ (x = 12 ∧ y = 4 ∧ z = 84) := by
  have hx : x ≤ 14 := by omega
  interval_cases x <;> omega

theorem mod_five : ∀ x y : ZMod 5, x ^ 2 - 5 * y ^ 2 ≠ 2 := by decide

theorem cubes_mod_nine : ∀ x : ZMod 9, x ^ 3 = 0 ∨ x ^ 3 = 1 ∨ x ^ 3 = 8 := by decide

theorem three_cubes_mod_nine : ∀ x ∈ ({0, 1, 8} : Finset (ZMod 9)), ∀ y ∈ ({0, 1, 8} : Finset (ZMod 9)), ∀ z ∈ ({0, 1, 8} : Finset (ZMod 9)),
    x + y + z ≠ 4 ∧ x + y + z ≠ 5 := by decide

theorem factoring (x y : ℤ) : x * y = 2 * x + 3 * y ↔ (x - 3) * (y - 2) = 6 := by
  constructor <;> intro h <;> linarith

theorem factoring_solutions (x y : ℤ) (h : (x - 3) * (y - 2) = 6) :
    (x, y) ∈ ({(4, 8), (5, 5), (6, 4), (9, 3), (2, -4), (1, -1), (0, 0), (-3, 1)} : Finset (ℤ × ℤ)) := by
  have hd : (x - 3) ∣ 6 := ⟨y - 2, h.symm⟩
  have h1 : x - 3 ≤ 6 := Int.le_of_dvd (by norm_num) hd
  have h2 : -(x - 3) ≤ 6 := Int.le_of_dvd (by norm_num) ((neg_dvd).mpr hd)
  have h3 : -3 ≤ x := by linarith
  have h4 : x ≤ 9 := by linarith
  clear hd
  interval_cases x
  all_goals first
    | (exfalso; omega)
    | (have hy : y = 1 := by omega
       subst hy; decide)
    | (have hy : y = 0 := by omega
       subst hy; decide)
    | (have hy : y = -1 := by omega
       subst hy; decide)
    | (have hy : y = -4 := by omega
       subst hy; decide)
    | (have hy : y = 8 := by omega
       subst hy; decide)
    | (have hy : y = 5 := by omega
       subst hy; decide)
    | (have hy : y = 4 := by omega
       subst hy; decide)
    | (have hy : y = 3 := by omega
       subst hy; decide)

theorem circle_param (t : ℚ) : ((1 - t ^ 2) / (1 + t ^ 2)) ^ 2 + (2 * t / (1 + t ^ 2)) ^ 2 = 1 := by
  have h : 1 + t ^ 2 ≠ 0 := by positivity
  first | (field_simp; done) | (field_simp; ring1)

theorem triples (m n : ℤ) : (m ^ 2 - n ^ 2) ^ 2 + (2 * m * n) ^ 2 = (m ^ 2 + n ^ 2) ^ 2 := by ring

theorem fermat_four (x y z : ℤ) (hx : x ≠ 0) (hy : y ≠ 0) : x ^ 4 + y ^ 4 ≠ z ^ 2 := not_fermat_42 hx hy

theorem pell_small : (3 : ℤ) ^ 2 - 2 * 2 ^ 2 = 1 ∧ (17 : ℤ) ^ 2 - 2 * 12 ^ 2 = 1 := by norm_num

theorem pell_61 : (1766319049 : ℤ) ^ 2 - 61 * 226153980 ^ 2 = 1 := by norm_num

theorem chord (x : ℤ) : x ^ 3 + 17 - (x + 5) ^ 2 = (x + 2) * (x + 1) * (x - 4) := by ring

theorem points_17 : (3 : ℤ) ^ 2 = (-2) ^ 3 + 17 ∧ (4 : ℤ) ^ 2 = (-1) ^ 3 + 17 ∧ (5 : ℤ) ^ 2 = 2 ^ 3 + 17 ∧ (9 : ℤ) ^ 2 = 4 ^ 3 + 17 ∧
    (23 : ℤ) ^ 2 = 8 ^ 3 + 17 ∧ (282 : ℤ) ^ 2 = 43 ^ 3 + 17 ∧ (375 : ℤ) ^ 2 = 52 ^ 3 + 17 ∧ (378661 : ℤ) ^ 2 = 5234 ^ 3 + 17 := by norm_num

theorem elkies_frye : (95800 : ℤ) ^ 4 + 217519 ^ 4 + 414560 ^ 4 = 422481 ^ 4 := by norm_num

theorem taxicab : (1 : ℤ) ^ 3 + 12 ^ 3 = 1729 ∧ (9 : ℤ) ^ 3 + 10 ^ 3 = 1729 := by norm_num

theorem forty_two : (-80538738812075974 : ℤ) ^ 3 + 80435758145817515 ^ 3 + 12602123297335631 ^ 3 = 42 := by norm_num

theorem ramanujan_nagell : (2 : ℤ) ^ 3 - 7 = 1 ^ 2 ∧ (2 : ℤ) ^ 4 - 7 = 3 ^ 2 ∧ (2 : ℤ) ^ 5 - 7 = 5 ^ 2 ∧ (2 : ℤ) ^ 7 - 7 = 11 ^ 2 ∧
    (2 : ℤ) ^ 15 - 7 = 181 ^ 2 := by norm_num

end WikiPhysics.DiophantineEquationBasics
