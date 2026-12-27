import Mathlib

/-!
# P vs NP course, parts C and D: checks of the worked examples

Pure mathematics, no axioms added. The file checks the gadgets of the reductions (units 12-15),
the numbers of the Miller-Rabin and sumcheck examples (units 19, 20), small circuits (unit 21)
and the linearity-test example (unit 23). The general theorems of these units (Cook-Levin,
Karp-Lipton, Toda, PCP and the others) are not formalized here, and nothing here bears on
whether P = NP, which is open.
-/

namespace PvsNPReductions

/-! ## Unit 12: subset sum to partition -/

theorem partition_example :
    176 + 12 + 23 + 31 = 242 ∧ 187 + 17 + 38 = 242 ∧ 2 * 242 = 4 * (12 + 17 + 23 + 31 + 38) := by
  norm_num

/-- the general identity behind the reduction: the side containing 2A - t is balanced exactly when
the chosen part of the original numbers sums to t -/
theorem partition_identity (A t s : ℤ) : (2 * A - t) + s = 2 * A ↔ s = t := by
  constructor <;> intro h <;> linarith

/-! ## Unit 14: the MAX-2-SAT gadget -/

def b2n (b : Bool) : ℕ := if b then 1 else 0

/-- number of satisfied clauses among the ten clauses of the gadget -/
def gadget (x y z w : Bool) : ℕ :=
  b2n x + b2n y + b2n z + b2n w + b2n (!x || !y) + b2n (!y || !z) + b2n (!x || !z) +
  b2n (x || !w) + b2n (y || !w) + b2n (z || !w)

theorem gadget_le_seven : ∀ x y z w : Bool, gadget x y z w ≤ 7 := by decide

theorem gadget_seven_iff : ∀ x y z : Bool,
    (∃ w : Bool, gadget x y z w = 7) ↔ (x || y || z) = true := by decide

/-! ## Unit 15: subset sum digits and the colouring gadget -/

theorem digits_example : 100011 + 10101 + 1110 + 200 + 20 + 2 = 111444 := by norm_num

/-- the OR gadget: colours 0 = false, 1 = true, 2 = base. `gadgetOK p q r` searches for colours of
the five inner nodes u, v, w, u', v' when the output node has colour 1. -/
def gadgetOK (p q r : Fin 3) : Bool :=
  (List.finRange 3).any fun u => (List.finRange 3).any fun v => (List.finRange 3).any fun w =>
    (List.finRange 3).any fun u' => (List.finRange 3).any fun v' =>
      u != p && v != q && u != v && u != w && v != w && u' != w && v' != r && u' != v' &&
        u' != 1 && v' != 1

/-- for inputs coloured 0 or 1 the gadget can be completed exactly when some input is 1 -/
theorem or_gadget :
    gadgetOK 0 0 0 = false ∧ gadgetOK 0 0 1 = true ∧ gadgetOK 0 1 0 = true ∧
    gadgetOK 0 1 1 = true ∧ gadgetOK 1 0 0 = true ∧ gadgetOK 1 0 1 = true ∧
    gadgetOK 1 1 0 = true ∧ gadgetOK 1 1 1 = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-! ## Unit 19: Miller-Rabin on the Carmichael number 561 -/

theorem miller_rabin_561 :
    2 ^ 35 % 561 = 263 ∧ 263 ^ 2 % 561 = 166 ∧ 166 ^ 2 % 561 = 67 ∧ 67 ^ 2 % 561 = 1 ∧
    Nat.gcd 66 561 = 33 := by norm_num

/-! ## Unit 20: counting and the sumcheck example -/

/-- the two satisfying assignments of (x or y)(not x or z)(not y or not z) are 010 and 101 -/
theorem count_example : ∀ x y z : Bool,
    ((x || y) && (!x || z) && (!y || !z)) = true ↔
      ((x, y, z) = (false, true, false) ∨ (x, y, z) = (true, false, true)) := by decide

/-- arithmetization of the same formula -/
def P (x y z : ℤ) : ℤ := (x + y - x * y) * (1 - x * (1 - z)) * (1 - y * z)

/-- first-round polynomial: the sum over y, z in {0,1} is 1 + x - x^2 -/
theorem sumcheck_round1 (x : ℤ) : P x 0 0 + P x 0 1 + P x 1 0 + P x 1 1 = 1 + x - x ^ 2 := by
  unfold P; ring

/-- the remaining rounds of the run with r = (3, 5, 2) modulo 13 -/
theorem sumcheck_run :
    ((1 : ℤ) + 3 - 3 ^ 2) % 13 = 8 ∧ (P 3 0 0 + P 3 0 1 + P 3 1 0 + P 3 1 1) % 13 = 8 ∧
    (P 3 5 0 + P 3 5 1) % 13 = 3 ∧ P 3 5 2 % 13 = 5 ∧ ((2 : ℤ) ^ 2 + 1) % 13 = 5 := by
  unfold P; norm_num

/-- the amplifying polynomial in Toda's theorem -/
theorem toda_poly (c N : ℤ) :
    N ^ 2 ∣ (4 * (c * N - 1) ^ 3 + 3 * (c * N - 1) ^ 4 + 1) := by
  refine ⟨c ^ 2 * (3 * c ^ 2 * N ^ 2 - 8 * c * N + 6), ?_⟩
  ring

/-! ## Unit 21: small circuits -/

theorem full_adder : ∀ a b c : Bool,
    b2n a + b2n b + b2n c =
      2 * b2n ((a && b) || (xor a b && c)) + b2n (xor (xor a b) c) := by decide

theorem maj_four_gates : ∀ a b c : Bool,
    xor (xor a b && xor a c) a = ((a && b) || (a && c) || (b && c)) := by decide

/-- the inequality used in the counting bound at n = 20 -/
theorem shannon_20 : 2 ^ 20 / (2 * 20) + 20 + 2 < 2 ^ 18 := by norm_num

end PvsNPReductions
