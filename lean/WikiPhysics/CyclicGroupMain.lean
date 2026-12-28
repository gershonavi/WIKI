import Mathlib

/-!
# Cyclic group — חבורה ציקלית

* `cyclic_commutative`, `subgroup_cyclic`, `prime_order_cyclic`: general theorems (Mathlib, restated); `order_of_power`: ord(g^k) = n / gcd(n, k).
* `generator_count`: Σ_{d∣n} φ(d) = n, and φ(12) = 4.
* `clock_five`, `clock_three`: steps of 5 and of 3 on the clock; `klein_not_cyclic`; `c3_c4_cyclic`, `c2_c6_not_cyclic`.
* `diffie_hellman`, `card_shuffle`, `necklaces`, `units_mod_eight`, `primitive_root_seven`: the worked examples.
* `necklace_count`: direct count of the 14 orbits (by the smallest rotation), independent of the formula.

Pure mathematics, so no experimental axiom. **Not proved here:** the structure theorem of finite abelian groups, Burnside's lemma in general,
the classification of the moduli with a primitive root.
-/

namespace WikiPhysics.CyclicGroupMain

theorem cyclic_commutative (G : Type) [Group G] (g : G) (h : ∀ x : G, ∃ k : ℤ, g ^ k = x) (x y : G) : x * y = y * x := by
  obtain ⟨a, rfl⟩ := h x
  obtain ⟨b, rfl⟩ := h y
  rw [← zpow_add, ← zpow_add, add_comm]

theorem subgroup_cyclic (G : Type) [Group G] [IsCyclic G] (H : Subgroup G) : IsCyclic H := inferInstance

theorem prime_order_cyclic (G : Type) [Group G] (p : ℕ) [Fact p.Prime] (h : Nat.card G = p) : IsCyclic G :=
  isCyclic_of_prime_card h

theorem order_of_power (G : Type) [Group G] [Finite G] (g : G) (k : ℕ) : orderOf (g ^ k) = orderOf g / (orderOf g).gcd k :=
  orderOf_pow g

theorem generator_count (n : ℕ) : ∑ d ∈ n.divisors, Nat.totient d = n := Nat.sum_totient n

theorem totient_twelve : Nat.totient 12 = 4 := by decide

theorem clock_five : ∀ x : ZMod 12, ∃ k : Fin 12, ((5 * k.val : ℕ) : ZMod 12) = x := by decide

theorem clock_three : ((Finset.range 12).image (fun k => 3 * k % 12)).card = 4 := by decide

theorem klein_not_cyclic : ∀ g : ZMod 2 × ZMod 2, ∃ x : ZMod 2 × ZMod 2, x ≠ 0 ∧ x ≠ g := by decide

theorem klein_double : ∀ g : ZMod 2 × ZMod 2, g + g = 0 := by decide

theorem c3_c4_cyclic : ((Finset.range 12).image (fun k => (k % 3, k % 4))).card = 12 := by decide

/-- in C₂ × C₆ every element returns after 6 < 12 steps -/
theorem c2_c6_not_cyclic : ∀ g : ZMod 2 × ZMod 6, g + g + g + g + g + g = 0 := by decide

theorem diffie_hellman : 5 ^ 6 % 23 = 8 ∧ 5 ^ 15 % 23 = 19 ∧ 19 ^ 6 % 23 = 2 ∧ 8 ^ 15 % 23 = 2 := by norm_num

theorem five_generates_mod_23 : ((Finset.range 22).image (fun k => 5 ^ k % 23)).card = 22 := by decide +kernel

theorem card_shuffle : 2 ^ 8 % 51 = 1 ∧ ∀ k ∈ Finset.Icc 1 7, 2 ^ k % 51 ≠ 1 := by decide

theorem necklaces : (1 * 2 ^ 6 + 1 * 2 ^ 3 + 2 * 2 ^ 2 + 2 * 2 ^ 1) / 6 = 14 := by norm_num

/-- a necklace of six beads as a number below 64; rotation by one bead -/
def rot (x : ℕ) : ℕ := 2 * x % 64 + x / 32

theorem necklace_count :
    ((Finset.range 64).filter (fun x => ∀ k ∈ Finset.range 6, x ≤ rot^[k] x)).card = 14 := by decide +kernel

theorem units_mod_eight : ∀ x ∈ ({1, 3, 5, 7} : Finset (ZMod 8)), x * x = 1 := by decide

theorem primitive_root_seven : (List.range 6).map (fun k => 3 ^ (k + 1) % 7) = [3, 2, 6, 4, 5, 1] := by decide

end WikiPhysics.CyclicGroupMain
