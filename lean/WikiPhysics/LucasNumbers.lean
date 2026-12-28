import WikiPhysics.Basic

/-!
# Lucas numbers — מספרי לוקאס

* No experimental axiom: pure mathematics.
* `L`: 2, 1, and the sum rule. `closed_form`: L n = aⁿ + bⁿ for the two roots of x² = x + 1 (any a, b with a+b = 1, ab = −1).
* `L_fib`: L (n+1) = F n + F (n+2). `doubling`, `pythagoras`, `product`, `sum_rule`: the identities of the article, for the closed forms.
* `mod_five`: no Lucas number is divisible by 5. `primes`, `composite`: small cases.
* `ring_of_four`: seven independent sets in a 4-cycle. `trace_four`: trace of the transfer matrix. The general count and L_p ≡ 1 are proved in the text only.
-/

namespace WikiPhysics.LucasNumbers

def L : ℕ → ℤ
  | 0 => 2
  | 1 => 1
  | (n + 2) => L (n + 1) + L n

theorem values : (L 2, L 3, L 4, L 5, L 6, L 7, L 8, L 9, L 10) = (3, 4, 7, 11, 18, 29, 47, 76, 123) := rfl

theorem closed_form (a b : ℝ) (hs : a + b = 1) (hp : a * b = -1) :
    ∀ n : ℕ, (L n : ℝ) = a ^ n + b ^ n ∧ (L (n + 1) : ℝ) = a ^ (n + 1) + b ^ (n + 1) := by
  have ha : a ^ 2 = a + 1 := by linear_combination a * hs - hp
  have hb2 : b ^ 2 = b + 1 := by linear_combination b * hs - hp
  intro n
  induction n with
  | zero => constructor <;> simp [L] <;> linarith
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    have e : L (k + 1 + 1) = L (k + 1) + L k := rfl
    rw [e]; push_cast; rw [ih.1, ih.2]
    have h1 : a ^ (k + 1 + 1) = a ^ k * a ^ 2 := by ring
    have h2 : b ^ (k + 1 + 1) = b ^ k * b ^ 2 := by ring
    rw [h1, h2, ha, hb2]; ring

theorem L_fib : ∀ n : ℕ, L (n + 1) = Nat.fib n + Nat.fib (n + 2) ∧ L (n + 2) = Nat.fib (n + 1) + Nat.fib (n + 3) := by
  intro n
  induction n with
  | zero => constructor <;> decide
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    have e : L (k + 1 + 2) = L (k + 2) + L (k + 1) := rfl
    have f1 : Nat.fib (k + 1 + 1) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
    have f2 : Nat.fib (k + 1 + 3) = Nat.fib (k + 2) + Nat.fib (k + 3) := Nat.fib_add_two
    rw [e, ih.1, ih.2]
    omega

theorem doubling (u v : ℝ) : u ^ 2 + v ^ 2 = (u + v) ^ 2 - 2 * (u * v) := by ring
theorem pythagoras (u v : ℝ) : (u + v) ^ 2 - (u - v) ^ 2 = 4 * (u * v) := by ring
theorem product (u v : ℝ) : (u - v) * (u + v) = u ^ 2 - v ^ 2 := by ring

theorem identity_examples : (8 : ℤ) * 18 = 144 ∧ (47 : ℤ) = 7 ^ 2 - 2 ∧ (2207 : ℤ) = 47 ^ 2 - 2 ∧
    (18 : ℤ) ^ 2 - 5 * 8 ^ 2 = 4 ∧ (18 : ℤ) * 47 - 29 ^ 2 = 5 ∧ (4870847 : ℤ) = 2207 ^ 2 - 2 ∧
    (4870847 : ℤ) ^ 2 - 2 = 23725150497407 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

theorem sum_rule (n : ℕ) : ∑ k ∈ Finset.range (n + 1), L k = L (n + 2) - 1 := by
  induction n with
  | zero => decide
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have e : L (m + 1 + 2) = L (m + 2) + L (m + 1) := rfl
    rw [e]; ring

theorem lucas_test : (5 : ℤ) * 29 ^ 2 + 20 = 65 ^ 2 ∧ (5 : ℤ) * 47 ^ 2 - 20 = 105 ^ 2 := by constructor <;> norm_num

theorem mod_five_cycle : ∀ n : ℕ, (L n % 5, L (n + 1) % 5) = (2, 1) ∨ (L n % 5, L (n + 1) % 5) = (1, 3) ∨
    (L n % 5, L (n + 1) % 5) = (3, 4) ∨ (L n % 5, L (n + 1) % 5) = (4, 2) := by
  intro n
  induction n with
  | zero => left; simp [L]
  | succ k ih =>
    have e : L (k + 1 + 1) = L (k + 1) + L k := rfl
    simp only [Prod.mk.injEq] at ih ⊢
    rw [e]
    omega

theorem mod_five (n : ℕ) : L n % 5 ≠ 0 := by
  have h := mod_five_cycle n
  simp only [Prod.mk.injEq] at h
  omega

theorem primes : Nat.Prime 7 ∧ Nat.Prime 11 ∧ Nat.Prime 29 ∧ Nat.Prime 47 ∧ Nat.Prime 199 ∧ Nat.Prime 521 ∧
    Nat.Prime 2207 ∧ Nat.Prime 3571 ∧ Nat.Prime 9349 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

theorem composite : (64079 : ℕ) = 139 * 461 ∧ (705 : ℕ) = 3 * 5 * 47 := by constructor <;> norm_num

theorem generating_value : |((2 - 0.1) / (1 - 0.1 - 0.1 ^ 2) : ℝ) - 2.13483| < 0.00001 := by
  rw [abs_lt]; constructor <;> norm_num

set_option maxRecDepth 20000 in
theorem ring_of_four : ((Finset.univ : Finset (Fin 4)).powerset.filter
    (fun s => ∀ i : Fin 4, ¬ (i ∈ s ∧ i + 1 ∈ s))).card = 7 := by decide

theorem trace_four : (!![(1 : ℤ), 1; 1, 0] ^ 4).trace = 7 := by
  decide

end WikiPhysics.LucasNumbers
