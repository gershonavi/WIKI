import WikiPhysics.Basic

/-!
# Lean (proof assistant) — the worked examples of the article "Lean (שפת תכנות)"

**No new experimental axiom.** This file checks, in Lean itself, every code example that the
article explains step by step:

* `N`, `N.add`: the natural numbers and addition defined from scratch (Peano style);
* `N.two_add_two`: `2 + 2 = 4` holds *by definition* (`rfl`): the kernel unfolds `add` twice;
* `N.add_zero`, `N.add_succ`: the two defining equations, again by `rfl`;
* `N.zero_add`: `0 + n = n` is *not* definitional and needs induction on `n`;
* `N.add_assoc`: associativity of the home-made addition, by induction;
* `and_swap_term`, `and_swap_tactic`, `and_swap_auto`: `p ∧ q → q ∧ p` in term mode, in tactic
  mode and by automation (Curry–Howard: a proof is a function);
* `modus_ponens`: `p → (p → q) → q` is function application;
* `gauss_sum`: `2 · (0 + 1 + ⋯ + n) = n (n + 1)` by induction, and `gauss_sum_100`: the case
  n = 100 gives 5050;
* `fib`, `fib_ten`: a recursive program and a check of its value `fib 10 = 55` by evaluation;
* `restEnergyMeV`, `rest_energy_within_error_bar`: the convention of this repository, applied to
  the electron rest energy `m_e c² / (e · 10⁶)` in MeV, using the CODATA 2022 bar on `m_e` that is
  already an axiom in `WikiPhysics.Basic` (published bar, not ours). The theorem proves that the
  value lies in (0.51099, 0.51100) MeV.
-/

namespace WikiPhysics.LeanProofAssistant

noncomputable section

/-- Natural numbers from scratch: zero, and the successor of a natural number. -/
inductive N where
  | zero : N
  | succ : N → N

namespace N

/-- Addition by recursion on the second argument. -/
def add : N → N → N
  | n, zero => n
  | n, succ m => succ (add n m)

instance : Add N := ⟨add⟩

def one : N := succ zero
def two : N := succ one
def three : N := succ two
def four : N := succ three

/-- `2 + 2 = 4` is true by unfolding the definitions. -/
theorem two_add_two : two + two = four := rfl

theorem add_zero (n : N) : n + zero = n := rfl

theorem add_succ (n m : N) : n + succ m = succ (n + m) := rfl

/-- `0 + n = n` needs induction. -/
theorem zero_add (n : N) : zero + n = n := by
  induction n with
  | zero => rfl
  | succ m ih => rw [add_succ, ih]

/-- Associativity, by induction on the last argument. -/
theorem add_assoc (a b c : N) : (a + b) + c = a + (b + c) := by
  induction c with
  | zero => rfl
  | succ k ih => rw [add_succ, add_succ, add_succ, ih]

end N

/-- Commutativity of conjunction, term mode: a proof is a function. -/
theorem and_swap_term (p q : Prop) : p ∧ q → q ∧ p :=
  fun h => ⟨h.2, h.1⟩

/-- The same theorem in tactic mode. -/
theorem and_swap_tactic (p q : Prop) : p ∧ q → q ∧ p := by
  intro h
  obtain ⟨hp, hq⟩ := h
  exact ⟨hq, hp⟩

/-- The same theorem by automation. -/
theorem and_swap_auto (p q : Prop) : p ∧ q → q ∧ p := by
  tauto

/-- Modus ponens is function application. -/
theorem modus_ponens (p q : Prop) : p → (p → q) → q :=
  fun hp hpq => hpq hp

/-- Gauss: twice the sum 0 + 1 + ⋯ + n equals n (n + 1). -/
theorem gauss_sum (n : ℕ) : 2 * (∑ i ∈ Finset.range (n + 1), i) = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

/-- n = 100: the sum is 5050. -/
theorem gauss_sum_100 : (∑ i ∈ Finset.range 101, i) = 5050 := by
  have h : 2 * (∑ i ∈ Finset.range 101, i) = 100 * 101 := gauss_sum 100
  omega

/-- A recursive program. -/
def fib : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | (n + 2) => fib n + fib (n + 1)

theorem fib_ten : fib 10 = 55 := by decide

/-- Electron rest energy in MeV, `m_e c² / (e · 10⁶)`. -/
def restEnergyMeV : ℝ := m_e * c ^ 2 / (e * 1e6)

/-- With the CODATA 2022 bar on `m_e`, the rest energy lies in (0.51099, 0.51100) MeV. -/
theorem rest_energy_within_error_bar :
    (0.51099 : ℝ) < restEnergyMeV ∧ restEnergyMeV < 0.51100 := by
  have h := m_e_bar
  have he : (0:ℝ) < e * 1e6 := by unfold e; norm_num
  unfold restEnergyMeV
  constructor
  · rw [lt_div_iff₀ he]
    unfold c e
    nlinarith [h.1]
  · rw [div_lt_iff₀ he]
    unfold c e
    nlinarith [h.2]

end

end WikiPhysics.LeanProofAssistant
