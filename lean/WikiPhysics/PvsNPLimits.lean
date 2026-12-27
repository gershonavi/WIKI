import Mathlib

/-!
# P vs NP course, parts E to G: checks of the worked examples

Pure mathematics, no axioms added. The file checks the examples of units 25-32 and of the
background lessons 6-8: the approximation of OR over F_3 (unit 25), the counting example of natural
proofs and the algebrisation example (unit 27), the random walk of Schoening (unit 29), the
sparsification numbers (unit 30), the crossing identity with one and with three bits (unit 31),
division-free determinants and Ryser's formula (background 6), a sorting network (background 7) and
the parity test and masking (background 8). The general theorems of these units (Razborov-Smolensky,
Razborov, Razborov-Rudich, Williams, PPSZ, the sparsification lemma, the 2026 refutations of ETH and
the 2026 separation of VP from VNP) are not formalized here, and nothing here bears on whether
P = NP, which is open.
-/

namespace PvsNPLimits

def b2z (n : ℕ) [NeZero n] (b : Bool) : ZMod n := if b then 1 else 0

/-! ## Unit 25: approximating OR over the field with three elements -/

/-- one random set {1,2,3}: wrong only at 111 -/
theorem or_one_set : ∀ x y z : Bool,
    ((b2z 3 x + b2z 3 y + b2z 3 z) ^ 2 = b2z 3 (x || y || z)) ↔ ¬ (x = true ∧ y = true ∧ z = true) := by
  decide

/-- two sets {1,2} and {2,3}: exact on all eight inputs -/
theorem or_two_sets : ∀ x y z : Bool,
    1 - (1 - (b2z 3 x + b2z 3 y) ^ 2) * (1 - (b2z 3 y + b2z 3 z) ^ 2) = b2z 3 (x || y || z) := by
  decide

/-- the linear form 2(1+x+y+z) agrees with parity exactly when the weight is 1 or 2 -/
theorem linear_vs_parity : ∀ x y z : Bool,
    (2 * (1 + b2z 3 x + b2z 3 y + b2z 3 z) = b2z 3 (xor x (xor y z))) ↔
      ¬ (x = y ∧ y = z) := by decide

theorem depth_three_count : 3 * 2 * 4 + 4 + 1 = 29 ∧ 10 * 2 ^ 10 + 2 ^ 9 + 1 = 10753 := by norm_num

theorem smolensky_small : Nat.choose 3 0 + Nat.choose 3 1 + Nat.choose 3 2 = 7 := by decide

/-! ## Unit 26: the test graphs for n = 8, k = 4 -/

theorem clique_tests : Nat.choose 8 4 = 70 ∧ Nat.choose 5 1 = 5 ∧ (5 : ℚ) / 70 = 1 / 14 ∧
    Nat.choose 8 2 - (3 + 3 + 1) = 21 := by
  refine ⟨by decide, by decide, by norm_num, by decide⟩

/-! ## Unit 27: natural properties and algebrisation -/

/-- truth table of three bits stored in a number; bit (x + 2y + 4z) -/
def tt (f x y z : ℕ) : Bool := f.testBit (x + 2 * y + 4 * z)

/-- not constant on any of the six faces of the cube -/
def noConstFace (f : ℕ) : Bool :=
  [0, 1].all fun a =>
    (!(tt f a 0 0 == tt f a 0 1 && tt f a 0 1 == tt f a 1 0 && tt f a 1 0 == tt f a 1 1)) &&
    (!(tt f 0 a 0 == tt f 0 a 1 && tt f 0 a 1 == tt f 1 a 0 && tt f 1 a 0 == tt f 1 a 1)) &&
    (!(tt f 0 0 a == tt f 0 1 a && tt f 0 1 a == tt f 1 0 a && tt f 1 0 a == tt f 1 1 a))

theorem natural_count : ((List.range 256).filter noConstFace).length = 136 := by decide +kernel

/-- the polynomial q of the algebrisation example over F_5 -/
def q5 (x y : ZMod 5) : ZMod 5 := (1 + 2 * x) * (1 - x) * (1 - y)

theorem algebrisation_example :
    q5 2 3 = 0 ∧ q5 0 0 = 1 ∧ q5 1 0 = 0 ∧ q5 0 1 = 0 ∧ q5 1 1 = 0 := by decide

/-! ## Unit 29: random walks -/

/-- the average success probability of the three-variable example -/
theorem walk_average : (1 / 8 : ℚ) * 1 + 3 / 8 * (14881 / 19683) + 3 / 8 * (4160 / 6561) +
    1 / 8 * (4160 / 6561) = 6347 / 8748 := by norm_num

/-- the sum behind Schoening's bound -/
theorem schoening_sum (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℝ) * (1 / 2) ^ j = (3 / 2) ^ n := by
  have h := add_pow (1 / 2 : ℝ) 1 n
  have h2 : (1 / 2 : ℝ) + 1 = 3 / 2 := by norm_num
  rw [h2] at h
  rw [h]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [mul_comm]

/-- the hitting time j (2n - j) of the 2-SAT walk satisfies its recurrence -/
theorem hitting_time (n j : ℤ) :
    j * (2 * n - j) = 1 + ((j - 1) * (2 * n - (j - 1)) + (j + 1) * (2 * n - (j + 1))) / 2 := by
  have : (j - 1) * (2 * n - (j - 1)) + (j + 1) * (2 * n - (j + 1)) = 2 * (j * (2 * n - j) - 1) := by
    ring
  rw [this, Int.mul_ediv_cancel_left _ (by norm_num)]
  ring

/-! ## Unit 30: the constants for k = 3 -/

theorem sparsification_constants (α : ℚ) :
    2 * (2 * α) + 2 * (2 * (2 * α)) = 12 * α ∧ α * (12 * α) = 12 * α ^ 2 := by
  constructor <;> ring

/-! ## Unit 31: the crossing identity -/

def chi (b : Bool) : ℤ := if b then -1 else 1

/-- one bit: twice two crossing wires = row term + column term -/
theorem crossing_one_bit : ∀ x y u v : Bool,
    2 * (if x = v ∧ y = u then (1 : ℤ) else 0) =
      (if xor (xor x y) (xor u v) = false then
        chi (x && y) * chi (v && u) + chi (x && u) * chi (v && y) else 0) := by decide

/-- the exponent of the eight-square signs -/
def phi (p1 p2 p3 q1 q2 q3 : Bool) : Bool :=
  xor (xor (xor (xor (xor (xor (xor (xor (p1 && q1) (p1 && q2)) (p1 && q3)) (p2 && q2)) (p2 && q3))
    (p3 && q3)) (q1 && p2 && p3)) (p1 && q2 && p3)) (p1 && p2 && q3)

/-- three bits, given that the four strings have parity zero (v is then determined) -/
theorem crossing_three_bits : ∀ x1 x2 x3 y1 y2 y3 u1 u2 u3 : Bool,
    2 * (if x1 = xor (xor x1 y1) u1 ∧ x2 = xor (xor x2 y2) u2 ∧ x3 = xor (xor x3 y3) u3
          then (1 : ℤ) else 0) =
      chi (xor (phi x1 x2 x3 y1 y2 y3)
        (phi (xor (xor x1 y1) u1) (xor (xor x2 y2) u2) (xor (xor x3 y3) u3) u1 u2 u3)) +
      chi (xor (phi x1 x2 x3 u1 u2 u3)
        (phi (xor (xor x1 y1) u1) (xor (xor x2 y2) u2) (xor (xor x3 y3) u3) y1 y2 y3)) := by
  decide +kernel

/-- the count done by hand: Z = 35, row term 50, column term 20 -/
theorem crossing_count : (1 * 3 + 2 * 1) * (1 * 2 + 1 * 5) = 35 ∧
    (-1 : ℤ) * 1 + 3 * 17 = 50 ∧ (-8 : ℤ) * 2 + 9 * 4 = 20 ∧ (50 : ℤ) + 20 = 2 * 35 := by norm_num

/-- the saving with blocks of q bits: 3q + 2 < 4q exactly from q = 3 on -/
theorem block_saving (q : ℕ) : 3 * q + 2 < 4 * q ↔ 3 ≤ q := by omega

/-! ## Unit 32: the Euclidean computation -/

theorem hub_saving (k : ℚ) : 4 * (2 / 9) * (1 / 9) * k - (2 / 9) ^ 2 * k = 4 / 81 * k := by ring

/-! ## Background 6: division-free determinant, Ryser, backward pass -/

theorem det_two_by_two (a b c d : ℤ) :
    1 + ((a - 1) + (d - 1)) + ((a - 1) * (d - 1) - b * c) = a * d - b * c := by ring

theorem ryser_two (a b c d : ℤ) : (a + b) * (c + d) - a * c - b * d = a * d + b * c := by ring

theorem backward_example : (2 + 3) * 3 * 4 = 60 ∧ 2 * 4 + 2 * 3 * 4 = 32 ∧ 20 + 12 = 32 := by norm_num

/-! ## Background 7: a sorting network with five comparators -/

def cmp4 (l : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let (a, b, c, d) := l
  let (a, b) := (min a b, max a b)
  let (c, d) := (min c d, max c d)
  let (a, c) := (min a c, max a c)
  let (b, d) := (min b d, max b d)
  (a, min b c, max b c, d)

theorem network_sorts_all (a b c d : ℕ) :
    (cmp4 (a, b, c, d)).1 ≤ (cmp4 (a, b, c, d)).2.1 ∧
    (cmp4 (a, b, c, d)).2.1 ≤ (cmp4 (a, b, c, d)).2.2.1 ∧
    (cmp4 (a, b, c, d)).2.2.1 ≤ (cmp4 (a, b, c, d)).2.2.2 := by
  simp only [cmp4]
  omega

theorem network_example : cmp4 (3, 1, 4, 2) = (1, 2, 3, 4) := by decide

/-! ## Background 8: the parity test and masking -/

theorem parity_test : ∀ y1 y2 : Bool,
    chi (xor (y1 && false) (y2 && false)) + chi (xor (y1 && false) (y2 && true)) +
      chi (xor (y1 && true) (y2 && false)) + chi (xor (y1 && true) (y2 && true)) =
      if y1 = false ∧ y2 = false then 4 else 0 := by decide

/-- masking the constant guess 0 of the bit y ∧ z: the sum over the four masks is 2 chi(y ∧ z),
that is, the average is one half times the right sign, at every point -/
theorem masking_example : ∀ y z : Bool,
    ([false, true].map fun r => ([false, true].map fun s =>
      chi (xor (xor (r && z) (y && s)) (r && s))).sum).sum = 2 * chi (y && z) := by decide

/-- masking in general: the correction for the masks of a bilinear form -/
theorem masking_general {V : Type*} [AddCommGroup V] (B : V →+ V →+ ZMod 2) (y z r s : V) :
    B (y + r) (z + s) = B y z + B r z + B y s + B r s := by
  simp only [map_add, AddMonoidHom.add_apply]
  ring

end PvsNPLimits
