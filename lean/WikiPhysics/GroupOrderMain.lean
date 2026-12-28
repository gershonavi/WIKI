import Mathlib

/-!
# Order (group theory) — סדר

General facts (Mathlib): `pow_eq_one_iff`, `order_dvd_card`, `pow_card`, `cauchy`, `order_of_power`, `lagrange`, `coprime_product`.
* `exponent_two_abelian`: a² = 1 for all a makes the group commutative.
* `powers_mod_seven`, `orders_mod_thirteen`, `order_two_mod_41`: orders in multiplicative groups; `shuffle_out`, `shuffle_in`: 2 has order 8
  modulo 51 and order 52 modulo 53; `rsa`: the example modulo 33; `mersenne_eleven`.
* `two_reflections`: x ↦ 2 − x after x ↦ 1 − x is x ↦ x + 1; `matrix_order_six`; `necklaces`; `s5_classes`.

Pure mathematics, so no experimental axiom. **Not proved here:** Sylow's theorems, the value 180180 of Landau's function, the crystallographic
restriction as a theorem on lattices, the Burnside problem.
-/

namespace WikiPhysics.GroupOrderMain

theorem pow_eq_one_iff {G : Type*} [Group G] (a : G) (k : ℕ) : a ^ k = 1 ↔ orderOf a ∣ k := orderOf_dvd_iff_pow_eq_one.symm

theorem order_dvd_card {G : Type*} [Group G] [Fintype G] (a : G) : orderOf a ∣ Fintype.card G := orderOf_dvd_card

theorem pow_card {G : Type*} [Group G] [Fintype G] (a : G) : a ^ Fintype.card G = 1 := pow_card_eq_one

theorem lagrange {G : Type*} [Group G] (H : Subgroup G) : Nat.card H ∣ Nat.card G := Subgroup.card_subgroup_dvd_card H

theorem cauchy {G : Type*} [Group G] [Fintype G] (p : ℕ) [Fact p.Prime] (h : p ∣ Fintype.card G) : ∃ x : G, orderOf x = p :=
  exists_prime_orderOf_dvd_card p h

theorem order_of_power {G : Type*} [Group G] [Finite G] (a : G) (k : ℕ) : orderOf (a ^ k) = orderOf a / Nat.gcd (orderOf a) k :=
  orderOf_pow a

theorem coprime_product {G : Type*} [Group G] (a b : G) (h : Commute a b) (hc : (orderOf a).Coprime (orderOf b)) :
    orderOf (a * b) = orderOf a * orderOf b := h.orderOf_mul_eq_mul_orderOf_of_coprime hc

theorem exponent_two_abelian {G : Type*} [Group G] (h : ∀ a : G, a * a = 1) (a b : G) : a * b = b * a := by
  have inv : ∀ x : G, x⁻¹ = x := fun x => inv_eq_of_mul_eq_one_left (h x)
  calc a * b = (a * b)⁻¹ := (inv _).symm
    _ = b⁻¹ * a⁻¹ := mul_inv_rev a b
    _ = b * a := by rw [inv, inv]

theorem powers_mod_seven : (List.range 6).map (fun k => 3 ^ (k + 1) % 7) = [3, 2, 6, 4, 5, 1] ∧ 2 ^ 3 % 7 = 1 ∧ 2 ^ 100 % 7 = 2 := by
  refine ⟨by decide, by norm_num, by norm_num⟩

theorem orders_mod_thirteen : ∀ x ∈ Finset.Icc 1 12, x ^ 12 % 13 = 1 := by decide +kernel

theorem two_generates_mod_thirteen : 2 ^ 6 % 13 = 12 ∧ 2 ^ 4 % 13 = 3 := by norm_num

theorem order_two_mod_41 : 2 ^ 20 % 41 = 1 ∧ 2 ^ 10 % 41 = 40 ∧ 2 ^ 4 % 41 = 16 := by norm_num

theorem shuffle_out : 2 ^ 8 % 51 = 1 ∧ ∀ k ∈ Finset.Icc 1 7, 2 ^ k % 51 ≠ 1 := by decide +kernel

theorem shuffle_in : 2 ^ 52 % 53 = 1 ∧ ∀ k ∈ Finset.Icc 1 51, 2 ^ k % 53 ≠ 1 := by decide +kernel

theorem rsa : ∀ m ∈ Finset.range 33, (m ^ 3 % 33) ^ 7 % 33 = m := by decide +kernel

theorem mersenne_eleven : 2 ^ 11 - 1 = 23 * 89 ∧ 22 % 11 = 0 ∧ 88 % 11 = 0 := by norm_num

theorem two_reflections (x : ℝ) : (fun y => 2 - y) ((fun y => 1 - y) x) = x + 1 := by
  show 2 - (1 - x) = x + 1
  ring

theorem matrix_order_six : (!![0, -1; 1, 1] : Matrix (Fin 2) (Fin 2) ℤ) ^ 6 = 1 ∧ (!![0, -1; 1, 1] : Matrix (Fin 2) (Fin 2) ℤ) ^ 3 = -1 ∧
    (!![0, -1; 1, 1] : Matrix (Fin 2) (Fin 2) ℤ) ^ 2 ≠ 1 := by decide +kernel

theorem necklaces : (∑ d ∈ Nat.divisors 6, Nat.totient d * 2 ^ (6 / d)) = 6 * 14 := by decide +kernel

theorem s5_classes : 24 + 30 + 20 + 20 + 25 + 1 = Nat.factorial 5 := by decide

end WikiPhysics.GroupOrderMain
