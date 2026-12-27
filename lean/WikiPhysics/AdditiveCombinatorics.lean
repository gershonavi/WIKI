import Mathlib

/-!
# Additive combinatorics — קומבינטוריקה אדיטיבית

* `sum_*`, `prod_*`: sizes of sumsets and product sets of {1,2,3,4} and {1,2,4,8}, by computation.
* `cauchy_davenport`: Mathlib's theorem, restated; `mod7`: the worked example; `mod6_fails`: primality is needed.
* `equality_step`: x < z < y-type step: if a+c lies strictly between a+b and b+c and must equal 2b, the differences agree.
* `ruzsa_injective`: the map (x, b) ↦ (a_x − b, b − c_x) of the triangle inequality is injective.
* `energy_*`: additive energies 44 and 28; `energy_bound`.
* `middle_third`: the middle third modulo p = 3k + 2 is sum-free.
* `elekes_exponent`: 3 − 4/3 = (2/3)(5/2).

Pure mathematics, no experimental axiom. **Not proved here:** Plünnecke–Ruzsa, Freiman, Balog–Szemerédi–Gowers,
Szemerédi–Trotter and the cap-set bound, which the article only quotes.
-/

namespace WikiPhysics.AdditiveCombinatorics

open Finset
open scoped Pointwise

def A1 : Finset ℕ := {1, 2, 3, 4}
def A2 : Finset ℕ := {1, 2, 4, 8}

def sums (A B : Finset ℕ) : Finset ℕ := (A ×ˢ B).image (fun p => p.1 + p.2)
def prods (A B : Finset ℕ) : Finset ℕ := (A ×ˢ B).image (fun p => p.1 * p.2)

theorem sum_example : sums A1 {1, 2, 3} = {2, 3, 4, 5, 6, 7} := by decide

theorem sum_sizes : (sums A1 A1).card = 7 ∧ (sums A2 A2).card = 10 := by decide

theorem prod_sizes : (prods A1 A1).card = 9 ∧ (prods A2 A2).card = 7 := by decide

theorem two_dim : (sums {0, 1, 2, 100, 101, 102} {0, 1, 2, 100, 101, 102}).card = 15 := by decide +kernel

def energy (A : Finset ℕ) : ℕ := ((A ×ˢ A ×ˢ A ×ˢ A).filter (fun q => q.1 + q.2.1 = q.2.2.1 + q.2.2.2)).card

theorem energy_values : energy A1 = 44 ∧ energy A2 = 28 := by decide +kernel

theorem energy_bound : 4 ^ 4 ≤ 7 * 44 ∧ 4 ^ 4 ≤ 10 * 28 := by norm_num

theorem cauchy_davenport {p : ℕ} (hp : p.Prime) {s t : Finset (ZMod p)} (hs : s.Nonempty) (ht : t.Nonempty) :
    min p (s.card + t.card - 1) ≤ (s + t).card := ZMod.cauchy_davenport hp hs ht

theorem mod7 : ((({0, 1, 3} : Finset (ZMod 7)) ×ˢ ({0, 1} : Finset (ZMod 7))).image (fun q => q.1 + q.2)) = {0, 1, 2, 3, 4} := by
  decide

theorem mod6_fails : ((({0, 2, 4} : Finset (ZMod 6)) ×ˢ ({0, 2, 4} : Finset (ZMod 6))).image (fun q => q.1 + q.2)) = {0, 2, 4} := by
  decide

theorem equality_step (a b c : ℤ) (h : a + c = 2 * b) : c - b = b - a := by linarith

theorem ruzsa_injective {G : Type*} [AddCommGroup G] (α γ : G → G) (x y b b' : G)
    (hx : α x - γ x = x) (hy : α y - γ y = y) (h1 : α x - b = α y - b') (h2 : b - γ x = b' - γ y) : x = y ∧ b = b' := by
  have hxy : x = y := by
    rw [← hx, ← hy]
    calc α x - γ x = (α x - b) + (b - γ x) := by abel
      _ = (α y - b') + (b' - γ y) := by rw [h1, h2]
      _ = α y - γ y := by abel
  refine ⟨hxy, ?_⟩
  subst hxy
  exact sub_right_injective h1

theorem middle_third (k x y z : ℕ) (hx : k + 1 ≤ x ∧ x ≤ 2 * k + 1) (hy : k + 1 ≤ y ∧ y ≤ 2 * k + 1)
    (hz : k + 1 ≤ z ∧ z ≤ 2 * k + 1) : ¬ (x + y = z ∨ x + y = z + (3 * k + 2)) := by omega

theorem more_than_third (k : ℚ) (hk : 0 ≤ k) : 1 / 3 < (k + 1) / (3 * k + 1) := by
  rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith

theorem elekes_exponent : (3 : ℚ) - 4 / 3 = 2 / 3 * (5 / 2) := by norm_num

end WikiPhysics.AdditiveCombinatorics
