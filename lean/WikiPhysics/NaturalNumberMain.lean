import Mathlib

/-!
# Natural number — מספר טבעי

* `N`, `add`, `mul`: the natural numbers built from zero and successor, with the recursive definitions of the article.
  `zero_add`, `succ_add`, `add_comm`, `add_assoc`, `mul_add` are proved from scratch, exactly by the inductions of the article.
* `least_element`: every non-empty set of natural numbers has a least element.
* `division`: existence and uniqueness of quotient and remainder.
* `gauss_sum`, `odd_sum`, `euler_trap`: the sums and the warning example n² + n + 41.
* `cantor_pair_injective`: the diagonal numbering of pairs gives different numbers to different pairs; `cantor_examples`.
* `integers_from_pairs`: multiplication of pairs respects the equality (a,b) ~ (c,d) ⇔ a + d = c + b.

Pure mathematics, so no experimental axiom. **Not proved here:** Dedekind's uniqueness theorem, Gödel's theorems, the uncountability
of the reals.
-/

namespace WikiPhysics.NaturalNumberMain

inductive N where
  | zero : N
  | succ : N → N

namespace N

def add : N → N → N
  | a, zero => a
  | a, succ b => succ (add a b)

def mul : N → N → N
  | _, zero => zero
  | a, succ b => add (mul a b) a

theorem zero_add (b : N) : add zero b = b := by
  induction b with
  | zero => rfl
  | succ b ih => simp only [add, ih]

theorem succ_add (a b : N) : add (succ a) b = succ (add a b) := by
  induction b with
  | zero => rfl
  | succ b ih => simp only [add, ih]

theorem add_comm (a b : N) : add a b = add b a := by
  induction b with
  | zero => rw [zero_add]; rfl
  | succ b ih => rw [succ_add]; simp only [add, ih]

theorem add_assoc (a b d : N) : add (add a b) d = add a (add b d) := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [add, ih]

theorem mul_add (a b d : N) : mul a (add b d) = add (mul a b) (mul a d) := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [add, mul, ih, add_assoc]

theorem zero_ne_succ (a : N) : zero ≠ succ a := by intro h; cases h

theorem succ_injective (a b : N) (h : succ a = succ b) : a = b := by cases h; rfl

end N

theorem least_element (A : Set ℕ) (hA : A.Nonempty) : ∃ m ∈ A, ∀ n ∈ A, m ≤ n := by
  classical
  exact ⟨Nat.find hA, Nat.find_spec hA, fun n hn => Nat.find_min' hA hn⟩

theorem prime_divisor (m : ℕ) (h : 2 ≤ m) : ∃ p, p.Prime ∧ p ∣ m := Nat.exists_prime_and_dvd (by omega)

theorem division_exists (a b : ℕ) (hb : 0 < b) : ∃ q r, a = q * b + r ∧ r < b :=
  ⟨a / b, a % b, by rw [Nat.mul_comm]; exact (Nat.div_add_mod a b).symm, Nat.mod_lt a hb⟩

theorem division_unique (b q r q' r' : ℕ) (hr : r < b) (hr' : r' < b) (h : q * b + r = q' * b + r') : q = q' ∧ r = r' := by
  have hq : q = q' := by
    rcases Nat.lt_trichotomy q q' with h1 | h1 | h1
    · exfalso; nlinarith [Nat.mul_le_mul_right b h1]
    · exact h1
    · exfalso; nlinarith [Nat.mul_le_mul_right b h1]
  subst hq
  exact ⟨rfl, by omega⟩

theorem example_23 : 23 = 4 * 5 + 3 ∧ 1 * 2 ^ 4 + 0 * 2 ^ 3 + 1 * 2 ^ 2 + 1 * 2 + 1 = 23 := by norm_num

theorem billion_bits : 2 ^ 29 < 10 ^ 9 ∧ 10 ^ 9 < 2 ^ 30 := by norm_num

theorem gauss_sum (n : ℕ) : 2 * ∑ k ∈ Finset.range (n + 1), k = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, Nat.mul_add, ih]; ring

theorem odd_sum (n : ℕ) : ∑ k ∈ Finset.range n, (2 * k + 1) = n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

theorem euler_trap : (∀ n < 40, (n ^ 2 + n + 41).Prime) ∧ 40 ^ 2 + 40 + 41 = 41 ^ 2 := by
  constructor
  · intro n hn
    interval_cases n <;> norm_num
  · norm_num

/-! ### Numbering the pairs -/

/-- twice the number of the pair, which avoids the division by 2 -/
def pair2 (a b : ℕ) : ℕ := (a + b) * (a + b + 1) + 2 * b

theorem pair2_lt (a b a' b' : ℕ) (h : a + b < a' + b') : pair2 a b < pair2 a' b' := by
  unfold pair2
  have h1 : a + b + 1 ≤ a' + b' := h
  have h2 : (a + b + 1) * (a + b + 2) ≤ (a' + b') * (a' + b' + 1) := Nat.mul_le_mul h1 (by omega)
  nlinarith

theorem cantor_pair_injective (a b a' b' : ℕ) (h : pair2 a b = pair2 a' b') : a = a' ∧ b = b' := by
  have hs : a + b = a' + b' := by
    rcases Nat.lt_trichotomy (a + b) (a' + b') with h1 | h1 | h1
    · have := pair2_lt a b a' b' h1; omega
    · exact h1
    · have := pair2_lt a' b' a b h1; omega
  unfold pair2 at h
  rw [hs] at h
  omega

theorem cantor_examples : pair2 2 1 = 2 * 7 ∧ pair2 2 2 = 2 * 12 := by
  unfold pair2; norm_num

/-! ### Integers as pairs -/

theorem integers_from_pairs (a b d e a' b' : ℕ) (h : a + b' = a' + b) :
    (a * d + b * e) + (a' * e + b' * d) = (a' * d + b' * e) + (a * e + b * d) := by
  have h1 := congrArg (fun x => x * d) h
  have h2 := congrArg (fun x => x * e) h
  simp only at h1 h2
  nlinarith

end WikiPhysics.NaturalNumberMain
