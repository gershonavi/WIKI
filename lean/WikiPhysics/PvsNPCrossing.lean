import Mathlib

/-!
# P vs NP course, units 33 to 39: checks of the worked examples on note 000139

Pure mathematics, no axioms added. The file checks the hand computations of the lessons on the note
"P does not have circuits of linear size": the identity for two crossing wires on all sixteen cases,
its product over n bits, the interpolation of the sign, the numerical inequalities behind the
bounds 0.9 N and 1.997 N, the counting examples, the exact correction formula, the contradiction
"one half is not near an integer", and the masking identity for a permutation. The theorem of the
note itself is not formalized here: its own Lean development is published with it, and we did not
rerun it. Nothing here bears on whether P = NP, which is open.
-/

namespace PvsNPCrossing

/-! ## Unit 33: the identity modulo two and the counter modulo three -/

def z (b : Bool) : ℤ := if b then 1 else 0

def ind (p : Bool) : ℤ := if p then 1 else 0

theorem crossing_mod_two : ∀ x y u v : Bool,
    (ind (x == v) * ind (y == u) - (ind (x == y) * ind (u == v) + ind (x != u) * ind (y != v))) % 2
      = 0 := by decide

/-- five gates per input keep the residue modulo 3: (a, b) = (1,0) for 1, (0,1) for 2, (0,0) for 0 -/
theorem mod_three_step :
    let step := fun (a b x : Bool) => (xor (!b && x) a, xor ((a || b) && x) b)
    step false false true = (true, false) ∧ step true false true = (false, true) ∧
    step false true true = (false, false) ∧ step false false false = (false, false) ∧
    step true false false = (true, false) ∧ step false true false = (false, true) := by decide

/-! ## Unit 34: the language on the example -/

/-- the first list of the example: words as pairs of bits, a = (2, 0, 3, 1) -/
theorem language_example :
    let Y : ℕ → ℕ × ℕ := fun i => [(0, 1), (1, 1), (1, 0), (0, 0)].getD i (0, 0)
    let a : ℕ → ℕ := fun i => [2, 0, 3, 1].getD i 0
    let Z : ℕ → ℕ × ℕ := fun i => [(1, 1), (1, 0), (0, 1), (1, 1)].getD i (0, 0)
    ((List.range 4).map fun j => (Y (a j)).1 * (Z j).1 + (Y (a j)).2 * (Z j).2).sum % 2 = 1 := by
  decide

/-- the parameters for n = 64 and for n = 2 ^ 20 -/
theorem language_parameters : 3 * 2 * 2 ^ 2 = 24 ∧ 2 * 24 ≤ 64 - 3 ∧ 64 - 3 < 4 * 24 ∧
    3 * 8 * 2 ^ 8 = 6144 ∧ 128 * 6144 ≤ 2 ^ 20 - 10 ∧ 2 ^ 20 - 10 < 256 * 6144 := by norm_num

/-! ## Unit 35: two crossing wires -/

/-- the identity of the note on all sixteen cases, over the integers -/
theorem crossing : ∀ a a' b b' : Bool,
    ind (a == b) * ind (a' == b') = ind (a == a') * ind (b == b') - (z a - z b') * (z a' - z b) := by
  decide

def iota (a a' b b' : Bool) : ℤ := ind (a == a') * ind (b == b')
def alpha (a a' b b' : Bool) : ℤ := (z a - z b') * (z a' - z b)
def beta (a a' b b' : Bool) : ℤ := 2 * iota a a' b b' - alpha a a' b b'

theorem beta_sub_alpha : ∀ a a' b b' : Bool,
    beta a a' b b' - alpha a a' b b' = 2 * (ind (a == b) * ind (a' == b')) := by decide

theorem beta_add_alpha (a a' b b' : Bool) :
    beta a a' b b' + alpha a a' b b' = 2 * iota a a' b b' := by
  unfold beta; ring

/-- beta is a sum of three products across the second bipartition -/
theorem beta_three_products : ∀ a a' b b' : Bool,
    beta a a' b b' = ind (a != b') * ind (a' != b) + 2 * (ind (!a && !b') * ind (!a' && !b)) +
      2 * (ind (a && b') * ind (a' && b)) := by decide

/-- the product over n bits: 2 ^ n times the crossing of two wires of n bits -/
theorem crossing_n_bits (n : ℕ) (a a' b b' : Fin n → Bool) :
    ∏ i, (beta (a i) (a' i) (b i) (b' i) - alpha (a i) (a' i) (b i) (b' i)) =
      2 ^ n * ∏ i, (ind (a i == b i) * ind (a' i == b' i)) := by
  simp_rw [beta_sub_alpha, Finset.prod_mul_distrib]
  simp

/-- without the sign the whole product is a single product across the first bipartition -/
theorem no_sign_n_bits (n : ℕ) (a a' b b' : Fin n → Bool) :
    ∏ i, (beta (a i) (a' i) (b i) (b' i) + alpha (a i) (a' i) (b i) (b' i)) =
      2 ^ n * ∏ i, iota (a i) (a' i) (b i) (b' i) := by
  simp_rw [beta_add_alpha, Finset.prod_mul_distrib]
  simp

/-- the polynomial 17 - 10 j + 4 C(j,2) equals the sign (-1)^j on the window 2, 3, 4 -/
theorem sign_window : ∀ j ∈ ({2, 3, 4} : Finset ℕ),
    (17 : ℤ) - 10 * j + 4 * (Nat.choose j 2 : ℤ) = (-1) ^ j := by decide

/-- the numerical facts behind the two bounds of the lemma -/
theorem weight_bounds : 36 ^ 16 ≤ 2 ^ 83 ∧ 7 ^ 256 ≤ 2 ^ 719 ∧ 5 ^ 256 ≤ 2 ^ 595 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- merging the top when the share t of second terms is below 1/20, the sides otherwise -/
theorem saving (t : ℚ) :
    (t ≤ 1 / 20 → 1.9 * (1 - t) + 3 * t ≤ 1.955) ∧
    (1 / 20 ≤ t → 2 * (1 - t) + 1.997 * t ≤ 1.99985) := by
  constructor <;> intro h <;> norm_num at * <;> linarith

/-- making two unequal loads equal lowers the sum of squares -/
theorem energy (p q : ℚ) : 2 * ((p + q) / 2) ^ 2 = p ^ 2 + q ^ 2 - (p - q) ^ 2 / 2 := by ring

/-! ## Unit 36: transposing a square and the exact correction formula -/

/-- transposition moves the diagonal g by g -/
theorem transpose_is_translation (p : ℕ) (r g : Fin p → ZMod 2) : r + (r + g) = g := by
  have : r + r = 0 := by
    funext i; have : ∀ x : ZMod 2, x + x = 0 := by decide
    exact this (r i)
  rw [← add_assoc, this, zero_add]

/-- a product of exact values as a sum over the set of calls that are corrected -/
theorem correction {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : ι → ℝ) :
    ∏ i, A i = ∑ T : Finset ι, (∏ i ∈ T, (A i - B i)) * ∏ i ∈ Tᶜ, B i := by
  have h := Fintype.prod_add (fun i => A i - B i) B
  simpa using h

theorem correction_example : (0.9 : ℚ) ^ 3 = 0.729 ∧ (0.729 : ℚ) + 3 * 0.1 * 0.81 = 0.972 ∧
    (0.972 : ℚ) + 3 * 0.01 * 0.9 = 0.999 := by norm_num

/-! ## Unit 37: one half is not near an integer -/

theorem half_far (N : ℤ) : (1 / 2 : ℝ) ≤ |(1 / 2 : ℝ) - N| := by
  rcases le_or_gt N 0 with h | h
  · have : (N : ℝ) ≤ 0 := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith)]; linarith
  · have : (1 : ℝ) ≤ N := by exact_mod_cast h
    rw [abs_of_nonpos (by linarith)]; linarith

/-- no value can agree with itself plus one half, up to an integer and an error of 1/4 -/
theorem no_halving (V S : ℝ) (N : ℤ) (h1 : V = 1 / 2 + S) (h2 : |V - S - N| ≤ 1 / 4) : False := by
  have h := half_far N
  have : V - S - N = 1 / 2 - N := by rw [h1]; ring
  rw [this] at h2
  linarith

/-- thirty halvings with a hundred pieces each stay below the capacity 2 ^ 1024 -/
theorem pieces : 100 ^ 30 ≤ 2 ^ 1024 := by decide +kernel

/-! ## Unit 38: masks and permutations -/

/-- a permutation of the positions does not change an inner product -/
theorem inner_perm {ι : Type*} [Fintype ι] (e : Equiv.Perm ι) (A B : ι → ZMod 2) :
    ∑ i, A (e i) * B (e i) = ∑ i, A i * B i := Equiv.sum_comp e fun i => A i * B i

/-- the masking identity of the note: Y and Z need not be moved, only the masks D and E -/
theorem masks {ι : Type*} [Fintype ι] (e : Equiv.Perm ι) (Y Z D E : ι → ZMod 2) :
    ∑ i, (Y (e i) + D (e i)) * (Z i + E (e i)) =
      ∑ i, Y (e i) * Z i + ∑ i, D (e i) * Z i + ∑ i, (Y i + D i) * E i := by
  have h := Equiv.sum_comp e fun i => (Y i + D i) * E i
  rw [← h, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem collision_example : (Nat.factorial 4 : ℚ) / 4 ^ 4 = 24 / 256 ∧ (1 : ℚ) / 4 ^ 4 ≤ 24 / 256 := by
  constructor
  · norm_num [Nat.factorial]
  · norm_num

end PvsNPCrossing
