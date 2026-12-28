import WikiPhysics.Basic

/-!
# Bijection — פונקציה חד-חד-ערכית ועל

* No experimental axiom: pure mathematics.
* `bijective_iff_inverse`: a function has a two-sided inverse iff it is injective and surjective.
* `affine_bijective`, `affine_int_not_surjective`: 3x − 5 over ℝ and over ℤ.
* `shift_not_surjective`, `pred_not_injective`, `pred_shift`: g ∘ f = id without either being a bijection.
* `mul3_mod7`, `mul2_mod6`: multiplication on residues. `count_perm`: 3! = 6 bijections among 27 functions.
* `pairing_values`: the worked values of the diagonal numbering (the general bijection is not proved here). `cantor`: no surjection from ℕ onto its subsets.
-/

namespace WikiPhysics.BijectionBasics

theorem bijective_iff_inverse {X Y : Type} (f : X → Y) :
    Function.Bijective f ↔ ∃ g : Y → X, (∀ x, g (f x) = x) ∧ ∀ y, f (g y) = y :=
  Function.bijective_iff_has_inverse

theorem affine_bijective : Function.Bijective (fun x : ℝ => 3 * x - 5) := by
  constructor
  · intro a b h
    have h' : 3 * a - 5 = 3 * b - 5 := h
    linarith
  · intro y
    exact ⟨(y + 5) / 3, by show 3 * ((y + 5) / 3) - 5 = y; ring⟩

theorem affine_int_not_surjective : ¬ Function.Surjective (fun x : ℤ => 3 * x - 5) := by
  intro h
  obtain ⟨x, hx⟩ := h 0
  have h' : 3 * x - 5 = 0 := hx
  omega

theorem square_not_injective : ¬ Function.Injective (fun x : ℝ => x ^ 2) := by
  intro h
  have h2 : (-2 : ℝ) = 2 := h (by norm_num)
  norm_num at h2

theorem shift_not_surjective : ¬ Function.Surjective (fun n : ℕ => n + 1) := by
  intro h
  obtain ⟨n, hn⟩ := h 0
  have h' : n + 1 = 0 := hn
  omega

theorem pred_not_injective : ¬ Function.Injective (fun n : ℕ => n - 1) := by
  intro h
  have h2 : (0 : ℕ) = 1 := h (by norm_num)
  omega

theorem pred_shift (n : ℕ) : (n + 1) - 1 = n := by omega

theorem composition {X Y Z : Type} (f : X → Y) (g : Y → Z) (hf : Function.Bijective f) (hg : Function.Bijective g) :
    Function.Bijective (g ∘ f) := hg.comp hf

theorem finite_injective_iff (n : ℕ) (f : Fin n → Fin n) : Function.Injective f ↔ Function.Surjective f :=
  Finite.injective_iff_surjective

theorem mul3_mod7 : Function.Bijective (fun x : ZMod 7 => 3 * x) := by decide

theorem mul3_inverse : ∀ x : ZMod 7, 5 * (3 * x) = x := by decide

theorem mul2_mod6 : ¬ Function.Injective (fun x : ZMod 6 => 2 * x) := by decide

theorem count_perm : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by
  rw [Fintype.card_perm, Fintype.card_fin]; rfl

theorem complement_count : Nat.choose 5 2 = 10 ∧ Nat.choose 5 3 = 10 := by decide

def code (a b : ℕ) : ℕ := (a + b) * (a + b + 1) / 2 + b

theorem pairing_values : code 0 0 = 0 ∧ code 1 0 = 1 ∧ code 0 1 = 2 ∧ code 2 0 = 3 ∧ code 3 4 = 32 := by decide

theorem cantor (f : ℕ → Set ℕ) : ¬ Function.Surjective f := Function.cantor_surjective f

end WikiPhysics.BijectionBasics
