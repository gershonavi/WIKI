import WikiPhysics.Basic

/-!
# Proof theory — תורת ההוכחות

* No experimental axiom: logic and arithmetic.
* `hilbert_identity`: A → A built only from the schemes K and S and modus ponens, as in the five-line proof.
* `swap`, `compose`: proofs as programs. `not_not_em`: ¬¬(A ∨ ¬A) without classical axioms.
* `second_incompleteness_core`: from the derivability conditions, □G → □⊥ for the Gödel sentence.
  The box is an arbitrary operator on propositions with the stated properties; no coding of proofs is formalised here.
* `goodstein_three`, `goodstein_four`: the first values of the two sequences.
* The theorems of Gentzen, Kirby–Paris and Haken are quoted in the article, not proved here.
-/

namespace WikiPhysics.ProofTheoryBasics

theorem K (A B : Prop) : A → (B → A) := fun a _ => a
theorem S (A B C : Prop) : (A → (B → C)) → ((A → B) → (A → C)) := fun f g a => f a (g a)

theorem hilbert_identity (A : Prop) : A → A :=
  (S A (A → A) A (K A (A → A))) (K A A)

theorem swap (A B : Prop) : A ∧ B → B ∧ A := fun z => ⟨z.2, z.1⟩

theorem compose (A B C : Prop) : (A → B) → ((B → C) → (A → C)) := fun f g x => g (f x)

theorem not_not_em (A : Prop) : ¬¬(A ∨ ¬A) := fun h => h (Or.inr (fun a => h (Or.inl a)))

theorem resolution (p q : Prop) (h1 : p ∨ q) (h2 : ¬p ∨ q) (h3 : ¬q) : False := by
  rcases h1 with hp | hq
  · rcases h2 with hnp | hq
    · exact hnp hp
    · exact h3 hq
  · exact h3 hq

/-- □G → □⊥, with the distribution rule, □A → □□A, and the necessitated facts G → ¬□G and □G → ¬□G → ⊥. -/
theorem second_incompleteness_core (box : Prop → Prop) (G : Prop)
    (dist : ∀ A B : Prop, box (A → B) → box A → box B) (four : ∀ A : Prop, box A → box (box A))
    (fix : box (G → ¬ box G)) (logic : box (box G → (¬ box G → False))) : box G → box False := by
  intro h
  have h1 : box (box G) := four G h
  have h2 : box (¬ box G) := dist G (¬ box G) fix h
  have h3 : box (¬ box G → False) := dist (box G) (¬ box G → False) logic h1
  exact dist (¬ box G) False h3 h2

theorem lemma_saving : 2 ^ 10 = 1024 ∧ 2 * 10 = 20 ∧ 1024 / 20 = 51 := by decide

theorem goodstein_three : (3 : ℕ) + 1 - 1 = 3 ∧ (4 : ℕ) - 1 = 3 ∧ (3 : ℕ) - 1 = 2 ∧ (2 : ℕ) - 1 = 1 ∧ (1 : ℕ) - 1 = 0 := by
  decide

theorem goodstein_four : (3 : ℕ) ^ 3 - 1 = 26 ∧ (26 : ℕ) = 2 * 3 ^ 2 + 2 * 3 + 2 ∧ (2 : ℕ) * 4 ^ 2 + 2 * 4 + 2 - 1 = 41 ∧
    (2 : ℕ) * 5 ^ 2 + 2 * 5 + 1 - 1 = 60 ∧ (2 : ℕ) * 6 ^ 2 + 2 * 6 - 1 = 83 ∧ (83 : ℕ) = 2 * 6 ^ 2 + 1 * 6 + 5 ∧
    (2 : ℕ) * 7 ^ 2 + 1 * 7 + 5 - 1 = 109 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-- every descent in pairs ordered by the first entry, then the second, is finite -/
theorem pairs_well_founded : WellFounded (Prod.Lex (fun a b : ℕ => a < b) (fun a b : ℕ => a < b)) := by
  first
    | exact WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf
    | exact (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf

end WikiPhysics.ProofTheoryBasics
