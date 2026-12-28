import Mathlib

/-!
# P vs NP course, units 25b, 28b, 34 to 39b: checks of the worked steps

Pure mathematics, no axioms added. The file checks hand computations and small identities of the
lessons that prove, step by step, the note "P does not have circuits of linear size", and of the
lessons on the switching lemma and on circuits with modular gates. The theorem of the note itself
is not formalized here (its own Lean development is published with it, and we did not rerun it).
Nothing here bears on whether P = NP, which is open.
-/

namespace PvsNPPaperSteps

/-! ## Unit 35b: energy of a pair of wires -/

/-- the load of the thicker wire `n` and the difference `d`: `p ^ 2 = 2 Σ - d ^ 2` -/
theorem pair_identity (p0 p1 : ℝ) :
    (p0 + p1) ^ 2 = 2 * (p0 ^ 2 + p1 ^ 2) - (p0 - p1) ^ 2 := by ring

/-- the case of unequal loads, with the constants of the note (`H = 10240`) -/
theorem unequal_loads (n d S p t p1 : ℝ) (hp : p ^ 2 = 2 * S - d ^ 2) (hn : 0 ≤ n)
    (hd : n ^ 2 ≤ (10240 * d) ^ 2) (hS : 0 ≤ S) (ht : t ^ 2 ≤ 4 * n ^ 2) (h1 : p1 ^ 2 ≤ n ^ 2) :
    102 * 10240 ^ 2 * p ^ 2 + 20 * (t ^ 2 + p1 ^ 2) ≤ 204 * 10240 ^ 2 * S + 19 * S := by
  nlinarith

/-- a weighted mean of two energies below the target forces one of them below the target -/
theorem choose_merge (a b x y e : ℝ) (ha : 0 < a) (hb : 0 < b) (h : a * x + b * y ≤ (a + b) * e) :
    x ≤ e ∨ y ≤ e := by
  by_contra hc
  push Not at hc
  nlinarith [mul_lt_mul_of_pos_left hc.1 ha, mul_lt_mul_of_pos_left hc.2 hb]

/-! ## Unit 36b: signed selections -/

/-- the signs of the nonempty selections at one item with `d` edges add up to one -/
theorem one_item (d : ℕ) (hd : d ≠ 0) :
    ∑ r ∈ Finset.range (d + 1), (-1 : ℤ) ^ r * (d.choose r : ℤ) = 0 :=
  Int.alternating_sum_range_choose_of_ne hd

/-- the bound behind the random graph: `256 n s / m ^ 2 ≤ 1 / 2` when `m ≥ n / 16`, `s ≤ n / 2 ^ 17` -/
theorem graph_base (n s m : ℝ) (hn : 0 < n) (hm : n / 16 ≤ m) (hs : s ≤ n / 2 ^ 17) (h0 : 0 ≤ s) :
    256 * n * s ≤ m ^ 2 / 2 := by
  have h1 : (n / 16) ^ 2 ≤ m ^ 2 := by
    apply pow_le_pow_left₀ (by positivity) hm
  have h2 : 256 * n * s ≤ 256 * n * (n / 2 ^ 17) := by
    apply mul_le_mul_of_nonneg_left hs (by positivity)
  nlinarith

/-! ## Unit 36c: the robust polynomial for two factors -/

def P1 (z : ℚ) : ℚ := (2 * z - 1) * (z - z ^ 2)

theorem robust_two : P1 0.97 = 0.027354 ∧
    (0.97 : ℚ) * 0.97 + P1 0.97 * 0.97 + 0.97 * P1 0.97 = 0.99396676 ∧
    (0.9 : ℚ) * 0.1 + P1 0.9 * 0.1 + 0.9 * P1 0.1 = 0.0324 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [P1]

/-! ## Unit 37b: agreement along a cycle is invariance under a permutation -/

/-- shifting the site: the claimed values are correct exactly if the array is invariant -/
theorem copy_constraint {P G V : Type*} [AddCommGroup G] (hG : ∀ x : G, x + x = 0)
    (u : P → G → V) (π : P → P) (g : P → G) :
    (∀ p b, u p (b + g p) = u (π p) (b + g (π p))) ↔
      ∀ p a, u (π p) (a + (g p + g (π p))) = u p a := by
  constructor
  · intro h p a
    have := h p (a + g p)
    rw [add_assoc, hG, add_zero] at this
    rw [this, add_assoc]
  · intro h p b
    have := h p (b + g p)
    rw [← this]
    congr 1
    calc b + g p + (g p + g (π p)) = b + (g p + g p) + g (π p) := by abel
      _ = b + g (π p) := by rw [hG, add_zero]

/-- the example with two sites: the sum over the two variables is `-1` -/
theorem two_site_example :
    let s : Bool → Bool → ℤ := fun y y' => if y && y' then 0 else if y then -1 else 1
    s false false * s false false + s false true * s true false + s true false * s false true +
      s true true * s true true = -1 := by decide

/-! ## Unit 38: the signed measure on two items -/

theorem signed_measure :
    let g : Fin 2 → ℚ := ![3/4, 1/4]
    let d : Fin 2 → ℚ := ![-1/4, 1/4]
    let M := fun i j => g i * g j + d i * g j + g i * d j
    M 0 0 = 3/16 ∧ M 0 1 = 5/16 ∧ M 1 0 = 5/16 ∧ M 1 1 = 3/16 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> norm_num

/-! ## Unit 38b: the cocycle identity of the three hops -/

theorem cocycle {X K : Type*} [AddCommGroup X] [AddCommGroup K] (β : X →+ X →+ K)
    (x1 x2 z1 z2 : X) :
    β (x1 + z1) (x2 + z2) = (β x1 x2 + β z1 x2 + β x1 z2) + β z1 z2 := by
  simp only [map_add, AddMonoidHom.add_apply]
  abel

/-! ## Unit 38c: the weight of a permutation depends on it -/

/-- greedy routing on four positions, left digit first, has no collision -/
def ok (p : Equiv.Perm (Fin 4)) : Bool :=
  decide (((Finset.univ.image fun i : Fin 4 => ((p i).val / 2, i.val % 2))).card = 4)

theorem routable : (Finset.univ.filter fun p : Equiv.Perm (Fin 4) => ok p).card = 16 := by
  decide +kernel

def weight (p : Equiv.Perm (Fin 4)) : ℕ :=
  (Finset.univ.filter fun a : Equiv.Perm (Fin 4) => ok a && ok (a.symm.trans p)).card

theorem weights : ∀ p : Equiv.Perm (Fin 4), weight p = if ok p then 12 else 8 := by
  decide +kernel

/-! ## Unit 39b: interpolation at powers of two -/

theorem interpolation_one (a b : ℚ) :
    a + b = 3 / 2 * (a + b * 2) - 1 / 2 * (a + b * 4) := by ring

theorem interpolation_two (a b c : ℚ) :
    a + b + c = 35 / 16 * (a + b * 4 + c * 4 ^ 2) - 45 / 32 * (a + b * 8 + c * 8 ^ 2)
      + 7 / 32 * (a + b * 16 + c * 16 ^ 2) := by ring

/-! ## Unit 28b: a polynomial that amplifies a modulus -/

theorem amplify_two (x : ℤ) : 1 - (1 - x) ^ 2 * (1 + 2 * x) = 3 * x ^ 2 - 2 * x ^ 3 := by ring

/-- divisible by `p` becomes divisible by `p ^ 2`, and one modulo `p` becomes one modulo `p ^ 2` -/
theorem amplify (p x : ℤ) :
    (p ∣ x → p ^ 2 ∣ 3 * x ^ 2 - 2 * x ^ 3) ∧
    (p ∣ 1 - x → p ^ 2 ∣ 1 - (3 * x ^ 2 - 2 * x ^ 3)) := by
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k ^ 2 * (3 - 2 * (p * k)), by ring⟩
  · rintro ⟨k, hk⟩
    refine ⟨k ^ 2 * (1 + 2 * x), ?_⟩
    have : 1 - (3 * x ^ 2 - 2 * x ^ 3) = (1 - x) ^ 2 * (1 + 2 * x) := by ring
    rw [this, hk]; ring

theorem four_gates : (1216 + 0 + 89425 + 7425 : ℤ) % 9 = 2 := by norm_num

/-! ## Unit 29: correlation of two increasing functions of one bit -/

theorem harris_one_bit (r f0 f1 g0 g1 : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) (hf : f0 ≤ f1) (hg : g0 ≤ g1) :
    (r * f1 + (1 - r) * f0) * (r * g1 + (1 - r) * g0) ≤ r * (f1 * g1) + (1 - r) * (f0 * g0) := by
  have h : 0 ≤ r * (1 - r) * ((f1 - f0) * (g1 - g0)) :=
    mul_nonneg (mul_nonneg h0 (by linarith)) (mul_nonneg (by linarith) (by linarith))
  nlinarith

end PvsNPPaperSteps
