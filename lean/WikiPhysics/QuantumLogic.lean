import WikiPhysics.Basic

/-!
# Quantum logic (לוגיקה קוונטית)

The smallest failure of distributivity, in the lattice of subspaces of ℝ² (the real part of a qubit):
a = span{(1,1)}, b = span{(1,0)}, c = span{(0,1)}.

* a ∧ b = 0 and a ∧ c = 0 (two distinct lines meet only at the origin);
* b ∨ c = ℝ², so a ∧ (b ∨ c) = a ≠ 0 = (a ∧ b) ∨ (a ∧ c).
* Probabilities in the state |0⟩ = (1,0): P(b) = 1, P(c) = 0, P(a) = |(1,1)/√2 · (1,0)|² = 1/2.
* Classical (Boolean) propositions = sets: distributivity always holds.
* Complements are not unique: the line b has the complements c (orthogonal) and a (not orthogonal),
  both satisfying b ∧ x = 0 and b ∨ x = ℝ².
-/

namespace WikiPhysics.QuantumLogic

/-- a ∧ b = 0: a vector on both lines is zero. -/
theorem meet_a_b (s t : ℝ) (h : (s, s) = (t, (0 : ℝ))) : s = 0 ∧ t = 0 := by
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  exact ⟨h2, by rw [← h1, h2]⟩

/-- a ∧ c = 0. -/
theorem meet_a_c (s u : ℝ) (h : (s, s) = ((0 : ℝ), u)) : s = 0 ∧ u = 0 := by
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  exact ⟨h1, by rw [← h2, h1]⟩

/-- b ∨ c = ℝ²: every vector is a sum of a vector on b and a vector on c. -/
theorem join_b_c (x y : ℝ) : ∃ t u : ℝ, (x, y) = (t, (0 : ℝ)) + ((0 : ℝ), u) :=
  ⟨x, y, Prod.ext (by simp) (by simp)⟩

/-- In particular the spanning vector of a lies in b ∨ c, so a ∧ (b ∨ c) = a ≠ 0. -/
theorem a_in_join : ((1 : ℝ), (1 : ℝ)) = ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) := by simp

/-- a ∧ x = 0 and a ∨ x = ℝ² for x = b as well: complements of the line a are not unique. -/
theorem join_a_b (x y : ℝ) : ∃ s t : ℝ, (x, y) = (s, s) + (t, (0 : ℝ)) :=
  ⟨y, x - y, Prod.ext (by simp <;> ring) (by simp)⟩

theorem prob_a_in_zero : ((1 : ℝ) / Real.sqrt 2 * 1 + 1 / Real.sqrt 2 * 0) ^ 2 = 1 / 2 := by
  rw [mul_one, mul_zero, add_zero, div_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-- Boolean propositions (sets) are distributive. -/
theorem boolean_distributive {α : Type*} (p q r : Set α) : p ∩ (q ∪ r) = (p ∩ q) ∪ (p ∩ r) :=
  Set.inter_union_distrib_left p q r

end WikiPhysics.QuantumLogic
