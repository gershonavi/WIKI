import Mathlib

/-!
# Abstract algebra — אלגברה מופשטת

No experimental axiom: pure algebra.

* `cancel`, `unique_solution`, `inverse_of_product`: the free consequences of the group rules, proved from the rules.
* `lagrange`: from Mathlib. `no_subgroup_of_four`: a group with 6 elements has no subgroup with 4.
* `triangle_not_commutative`: r then s differs from s then r in the permutations of three corners.
* `minus_times_minus`: proved from the ring rules. `zero_divisor`, `seven_is_field_like`: clocks of 6 and 7. `fermat_example`: 3⁶ mod 7.
* `two_factorisations`, `norm_multiplicative`, `norm_two_impossible`: 6 = 2·3 = (1+√−5)(1−√−5), the norm a² + 5b² never equals 2 or 3.
* `crystal`: if 2x is an integer and |x| ≤ 1 then 2x ∈ {−2, −1, 0, 1, 2} (x = cos θ); `five_fold`: 0.618 is not an integer.
-/

namespace WikiPhysics.AbstractAlgebraBasics

theorem cancel {G : Type*} [Group G] (a b c : G) (h : a * b = a * c) : b = c := by
  have h1 : a⁻¹ * (a * b) = a⁻¹ * (a * c) := by rw [h]
  rwa [← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul, one_mul] at h1

theorem unique_solution {G : Type*} [Group G] (a b x : G) : a * x = b ↔ x = a⁻¹ * b := by
  constructor
  · intro h; rw [← h, ← mul_assoc, inv_mul_cancel, one_mul]
  · intro h; rw [h, ← mul_assoc, mul_inv_cancel, one_mul]

theorem inverse_of_product {G : Type*} [Group G] (a b : G) : (a * b) * (b⁻¹ * a⁻¹) = 1 := by
  rw [mul_assoc, ← mul_assoc b, mul_inv_cancel, one_mul, mul_inv_cancel]

theorem lagrange {G : Type*} [Group G] (H : Subgroup G) : Nat.card H ∣ Nat.card G := Subgroup.card_subgroup_dvd_card H

theorem no_subgroup_of_four {G : Type*} [Group G] (h : Nat.card G = 6) (H : Subgroup G) : Nat.card H ≠ 4 := by
  intro h4
  have d := lagrange H
  rw [h, h4] at d
  revert d; decide

/-- corners 0, 1, 2; r is the rotation, s fixes corner 0 -/
def r : Fin 3 → Fin 3 := ![1, 2, 0]
def s : Fin 3 → Fin 3 := ![0, 2, 1]

theorem triangle_not_commutative : (fun i => s (r i)) = ![2, 1, 0] ∧ (fun i => r (s i)) = ![1, 0, 2] ∧ (![2, 1, 0] : Fin 3 → Fin 3) ≠ ![1, 0, 2] := by
  refine ⟨by decide, by decide, by decide⟩

theorem minus_times_minus {R : Type*} [Ring R] (a b : R) : (-a) * (-b) = a * b := by
  have h0 : ∀ x : R, x * 0 = 0 := by
    intro x
    have h : x * 0 + x * 0 = x * 0 + 0 := by rw [← mul_add, add_zero, add_zero]
    exact add_left_cancel h
  have h1 : (-a) * (-b) + (-a) * b = 0 := by rw [← mul_add, neg_add_cancel, h0]
  have h2 : a * b + (-a) * b = 0 := by rw [← add_mul, add_neg_cancel, zero_mul]
  exact add_right_cancel (h1.trans h2.symm)

theorem zero_divisor : (2 : ZMod 6) * 3 = 0 ∧ (2 : ZMod 6) * 1 = 2 * 4 := by constructor <;> decide

theorem seven_is_field_like : ∀ a : ZMod 7, a ≠ 0 → ∃ b : ZMod 7, a * b = 1 := by decide

theorem fermat_example : 3 ^ 6 = 7 * 104 + 1 ∧ ∀ a : ZMod 7, a ≠ 0 → a ^ 6 = 1 := by
  constructor
  · norm_num
  · decide

/-- products in ℤ[√−5]: (a + b√−5)(c + d√−5) = (ac − 5bd) + (ad + bc)√−5 -/
def mulQ (p q : ℤ × ℤ) : ℤ × ℤ := (p.1 * q.1 - 5 * p.2 * q.2, p.1 * q.2 + p.2 * q.1)
def normQ (p : ℤ × ℤ) : ℤ := p.1 ^ 2 + 5 * p.2 ^ 2

theorem two_factorisations : mulQ (2, 0) (3, 0) = (6, 0) ∧ mulQ (1, 1) (1, -1) = (6, 0) := by constructor <;> decide

theorem norm_multiplicative (p q : ℤ × ℤ) : normQ (mulQ p q) = normQ p * normQ q := by
  unfold normQ mulQ; ring

theorem norm_two_impossible (a b : ℤ) : a ^ 2 + 5 * b ^ 2 ≠ 2 ∧ a ^ 2 + 5 * b ^ 2 ≠ 3 := by
  have key : ∀ n : ℤ, n < 5 → a ^ 2 + 5 * b ^ 2 = n → b = 0 := by
    intro n hn h
    by_contra hb
    have : 1 ≤ b ^ 2 := by
      have := sq_nonneg b
      have hne : b ^ 2 ≠ 0 := pow_ne_zero 2 hb
      omega
    nlinarith [sq_nonneg a]
  have sq : ∀ n : ℤ, a ^ 2 = n → n < 4 → a ≤ 1 ∧ -1 ≤ a := by
    intro n h hn
    constructor <;> nlinarith
  constructor
  · intro h
    have hb := key 2 (by norm_num) h
    rw [hb] at h
    have h' : a ^ 2 = 2 := by linarith
    obtain ⟨h1, h2⟩ := sq 2 h' (by norm_num)
    interval_cases a <;> omega
  · intro h
    have hb := key 3 (by norm_num) h
    rw [hb] at h
    have h' : a ^ 2 = 3 := by linarith
    obtain ⟨h1, h2⟩ := sq 3 h' (by norm_num)
    interval_cases a <;> omega

theorem crystal (x : ℝ) (n : ℤ) (h : 2 * x = n) (h1 : -1 ≤ x) (h2 : x ≤ 1) : n = -2 ∨ n = -1 ∨ n = 0 ∨ n = 1 ∨ n = 2 := by
  have a : (n : ℝ) ≤ 2 := by linarith
  have b : (-2 : ℝ) ≤ n := by linarith
  have a' : n ≤ 2 := by exact_mod_cast a
  have b' : -2 ≤ n := by exact_mod_cast b
  omega

theorem five_fold (n : ℤ) : ¬ (0.6 < (n : ℝ) ∧ (n : ℝ) < 0.7) := by
  rintro ⟨h1, h2⟩
  have a : (0 : ℝ) < n := by linarith
  have b : (n : ℝ) < 1 := by linarith
  have a' : (0 : ℤ) < n := by exact_mod_cast a
  have b' : n < (1 : ℤ) := by exact_mod_cast b
  omega

theorem gauge_bosons : 8 + 3 + 1 = 12 := by norm_num

end WikiPhysics.AbstractAlgebraBasics
