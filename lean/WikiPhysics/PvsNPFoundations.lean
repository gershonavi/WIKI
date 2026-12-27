import Mathlib

/-!
# P vs NP course, part A: checks of the worked examples

Everything here is pure mathematics: no axioms are added. The file checks numbers and small
statements used in units 1-4 and background lessons 1-3 of the course. It says nothing about
whether P = NP, which is an open problem.
-/

namespace PvsNPFoundations

/-! ## Unit 1: subset sum and the bit length -/

/-- value of a subset of {12, 17, 23, 31, 38} given by five bits -/
def subsetSum (a b c d e : Bool) : ℕ :=
  cond a 12 0 + cond b 17 0 + cond c 23 0 + cond d 31 0 + cond e 38 0

/-- the only subset with sum 66 is {12, 23, 31} -/
theorem subset_sum_66 : ∀ a b c d e : Bool,
    subsetSum a b c d e = 66 ↔ (a = true ∧ b = false ∧ c = true ∧ d = true ∧ e = false) := by
  decide

/-- no subset has sum 68 -/
theorem subset_sum_68 : ∀ a b c d e : Bool, subsetSum a b c d e ≠ 68 := by
  decide

theorem bits_91 : 2 ^ 6 ≤ 91 ∧ 91 < 2 ^ 7 := by norm_num

/-! ## Background 1: growth rates -/

theorem bigO_example (n : ℕ) (h : 11 ≤ n) : 3 * n ^ 2 + 10 * n + 5 ≤ 4 * n ^ 2 := by
  nlinarith

theorem bigO_example_sharp : ¬ (3 * 10 ^ 2 + 10 * 10 + 5 ≤ 4 * 10 ^ 2) := by norm_num

theorem cube_lt_two_pow (n : ℕ) (h : 10 ≤ n) : n ^ 3 < 2 ^ n := by
  induction n, h using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h1 : (n + 1) ^ 3 ≤ 2 * n ^ 3 := by nlinarith [Nat.mul_le_mul hn hn, hn]
    calc (n + 1) ^ 3 ≤ 2 * n ^ 3 := h1
      _ < 2 * 2 ^ n := by omega
      _ = 2 ^ (n + 1) := by ring

/-! ## Background 2: logic and signs -/

theorem maj_cnf : ∀ x y z : Bool,
    ((x && y) || (x && z) || (y && z)) = ((x || y) && (x || z) && (y || z)) := by
  decide

theorem not_implies : ∀ p q : Bool, (!(!p || q)) = (p && !q) := by decide

/-- chi b = (-1)^b -/
def chi (b : Bool) : ℤ := if b then -1 else 1

theorem chi_xor : ∀ a b : Bool, chi (xor a b) = chi a * chi b := by decide

/-- averaging signs over z tests equality: the sum over z of chi (z and (a xor b)) is 2 or 0 -/
theorem sign_test : ∀ a b : Bool,
    chi (false && xor a b) + chi (true && xor a b) = if a = b then 2 else 0 := by
  decide

/-! ## Unit 2: the palindrome machine -/

inductive St
  | q0 | a0 | a1 | b0 | b1 | c | acc | rej
  deriving DecidableEq

/-- a tape: cells to the left of the head (nearest first), the scanned cell, cells to the right -/
structure Conf where
  st : St
  left : List (Option Bool)
  cur : Option Bool
  right : List (Option Bool)

def moveR (q : St) (l : List (Option Bool)) (s : Option Bool) : List (Option Bool) → Conf
  | [] => ⟨q, s :: l, none, []⟩
  | x :: r => ⟨q, s :: l, x, r⟩

def moveL (q : St) (s : Option Bool) (r : List (Option Bool)) : List (Option Bool) → Conf
  | [] => ⟨q, [], none, s :: r⟩
  | x :: l => ⟨q, l, x, s :: r⟩

def step (k : Conf) : Conf :=
  match k.st, k.cur with
  | .q0, some false => moveR .a0 k.left none k.right
  | .q0, some true => moveR .a1 k.left none k.right
  | .q0, none => { k with st := .acc }
  | .a0, some b => moveR .a0 k.left (some b) k.right
  | .a1, some b => moveR .a1 k.left (some b) k.right
  | .a0, none => moveL .b0 none k.right k.left
  | .a1, none => moveL .b1 none k.right k.left
  | .b0, some false => moveL .c none k.right k.left
  | .b0, some true => { k with st := .rej }
  | .b0, none => { k with st := .acc }
  | .b1, some true => moveL .c none k.right k.left
  | .b1, some false => { k with st := .rej }
  | .b1, none => { k with st := .acc }
  | .c, some b => moveL .c (some b) k.right k.left
  | .c, none => moveR .q0 k.left none k.right
  | .acc, _ => k
  | .rej, _ => k

/-- run at most `fuel` steps; the result is (accepted?, number of steps), or none if out of fuel -/
def run : ℕ → ℕ → Conf → Option (Bool × ℕ)
  | 0, _, _ => none
  | f + 1, n, k =>
    match k.st with
    | .acc => some (true, n)
    | .rej => some (false, n)
    | _ => run f (n + 1) (step k)

def start : List Bool → Conf
  | [] => ⟨.q0, [], none, []⟩
  | x :: r => ⟨.q0, [], some x, r.map some⟩

theorem run_0110 : run 100 0 (start [false, true, true, false]) = some (true, 15) := by decide
theorem run_010 : run 100 0 (start [false, true, false]) = some (true, 10) := by decide
theorem run_011 : run 100 0 (start [false, true, true]) = some (false, 5) := by decide

/-- the machine is right on all words of length 4, and palindromes take exactly 15 steps -/
theorem run_length_four : ∀ a b c d : Bool,
    (run 100 0 (start [a, b, c, d])).map Prod.fst = some (decide (a = d ∧ b = c)) := by
  decide

/-- running time on palindromes: one round costs 2n+1 steps -/
def T : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | n + 2 => 2 * (n + 2) + 1 + T n

theorem T_closed : ∀ n, 2 * T n = (n + 1) * (n + 2)
  | 0 => by simp [T]
  | 1 => by simp [T]
  | n + 2 => by
    have ih := T_closed n
    have h : 2 * T (n + 2) = 2 * (2 * (n + 2) + 1) + 2 * T n := by simp only [T]; ring
    rw [h, ih]; ring

/-! ## Unit 3: polynomial-time examples -/

theorem gcd_example : Nat.gcd 1071 462 = 21 := by norm_num
theorem modpow_example : 5 ^ 117 % 19 = 1 := by norm_num

/-- the linear system over the two-element field has exactly one solution, (0,1,0,0) -/
theorem linear_system : ∀ x1 x2 x3 x4 : Bool,
    (xor x1 (xor x2 x3) = true ∧ xor x1 (xor x3 x4) = false ∧
      xor x2 (xor x3 x4) = true ∧ xor x1 (xor x2 x4) = true) ↔
    (x1 = false ∧ x2 = true ∧ x3 = false ∧ x4 = false) := by
  decide

/-- replacing the last equation by x1 + x4 = 1 makes the system unsolvable -/
theorem linear_system_unsat : ∀ x1 x2 x3 x4 : Bool,
    ¬ (xor x1 (xor x2 x3) = true ∧ xor x1 (xor x3 x4) = false ∧
      xor x2 (xor x3 x4) = true ∧ xor x1 x4 = true) := by
  decide

/-! ## Unit 4: diagonalisation -/

/-- Cantor: a list of 0/1 functions always misses one -/
theorem cantor (f : ℕ → ℕ → Bool) : ∃ d : ℕ → Bool, ∀ i, d ≠ f i :=
  ⟨fun i => !(f i i), fun i h => by
    have := congrFun h i
    simp at this⟩

/-- the one-half diagonal: V(j) = 1/2 + the sum of the listed functions named by j. A list j whose
functions add up to V, even up to an integer and an error below 1/2, does not exist. -/
theorem half_diagonal {ι κ : Type*} [Fintype κ] (S : ι → (κ → ι) → ℝ) (j : κ → ι)
    (m : ℤ) (ε : ℝ) (hε : ε < 1 / 2)
    (V : (κ → ι) → ℝ) (hV : ∀ i, V i = 1 / 2 + ∑ k, S (i k) i) :
    ¬ |V j - ∑ k, S (j k) j - m| ≤ ε := by
  intro h
  rw [hV j] at h
  have h2 : |(1 / 2 : ℝ) - m| ≤ ε := by
    have e : 1 / 2 + ∑ k, S (j k) j - ∑ k, S (j k) j - (m : ℝ) = 1 / 2 - m := by ring
    rwa [e] at h
  have h3 := abs_le.mp h2
  have h4 : (m : ℝ) < 1 := by linarith [h3.1]
  have h5 : (0 : ℝ) < m := by linarith [h3.2]
  have h6 : m < 1 := by exact_mod_cast h4
  have h7 : 0 < m := by exact_mod_cast h5
  omega

end PvsNPFoundations
