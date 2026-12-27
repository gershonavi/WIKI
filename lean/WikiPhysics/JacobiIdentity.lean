import Mathlib

/-!
# Jacobi identity — זהות יעקובי

* `cross_jacobi`: the identity for the cross product on ℝ³, written out in components;
  `cross_example`: the worked numbers.
* `commutator_jacobi`: the identity for commutators in any ring (associativity is all that is used).
* `adjoint_representation`, `leibniz_form`: the two reformulations, in any ring.
* `bad_bracket`: the antisymmetric bracket of the counterexample violates the identity.
* `family_jacobi`: the κ-family satisfies it for all κ (checked on the basis triple).
* `poisson_conserved`: if {·,·} is antisymmetric and satisfies Jacobi, {A,H} = {B,H} = 0 imply {H,{A,B}} = 0.
* `angular_momentum`: {L_x, L_y} = L_z from the explicit partial derivatives.
* `monopole`: with [π_i,π_j] = c B_k in a ring, the Jacobi identity forces Σ[π_i,B_i] = 0 if c is invertible.
* `graded_example`: [{A,B},C] + cyclic = 0 in any ring.

No experimental axiom: this is a mathematical article.
-/

namespace WikiPhysics.JacobiIdentity

def cr (a b : Fin 3 → ℚ) : Fin 3 → ℚ :=
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

theorem cross_jacobi (a b c : Fin 3 → ℚ) : cr a (cr b c) + cr b (cr c a) + cr c (cr a b) = 0 := by
  ext i
  fin_cases i <;> simp [cr] <;> ring

theorem cross_example :
    cr ![1, 0, 0] (cr ![1, 1, 0] ![0, 1, 2]) = ![0, -1, -2] ∧
      cr ![1, 1, 0] (cr ![0, 1, 2] ![1, 0, 0]) = ![-1, 1, 2] ∧
      cr ![0, 1, 2] (cr ![1, 0, 0] ![1, 1, 0]) = ![1, 0, 0] := by
  refine ⟨?_, ?_, ?_⟩ <;> (ext i; fin_cases i <;> simp [cr] <;> norm_num)

section ring
variable {R : Type*} [Ring R]

def br (x y : R) : R := x * y - y * x

theorem commutator_jacobi (x y z : R) : br x (br y z) + br y (br z x) + br z (br x y) = 0 := by
  unfold br; noncomm_ring

theorem leibniz_form (x y z : R) : br x (br y z) = br (br x y) z + br y (br x z) := by
  unfold br; noncomm_ring

theorem adjoint_representation (x y z : R) : br x (br y z) - br y (br x z) = br (br x y) z := by
  unfold br; noncomm_ring

theorem graded_example (a b c : R) :
    br (a * b + b * a) c + br (b * c + c * b) a + br (c * a + a * c) b = 0 := by
  unfold br; noncomm_ring

theorem monopole (px py pz bx yb zb k : R) (hx : br py pz = k * bx) (hy : br pz px = k * yb)
    (hz : br px py = k * zb) (kx : k * px = px * k) (ky : k * py = py * k) (kz : k * pz = pz * k)
    (hk : ∀ r : R, k * r = 0 → r = 0) : br px bx + br py yb + br pz zb = 0 := by
  apply hk
  have j := commutator_jacobi px py pz
  rw [hx, hy, hz] at j
  have e : ∀ p b : R, k * p = p * k → br p (k * b) = k * br p b := by
    intro p b h
    unfold br
    rw [mul_sub, ← mul_assoc, ← mul_assoc, ← mul_assoc, h]
  rw [e _ _ kx, e _ _ ky, e _ _ kz] at j
  rw [mul_add, mul_add]; exact j

end ring

/-- bracket on ℚ³ with [e₁,e₂] = p, [e₂,e₃] = q, [e₃,e₁] = r -/
def bk (p q r a b : Fin 3 → ℚ) : Fin 3 → ℚ := fun i =>
  (a 0 * b 1 - a 1 * b 0) * p i + (a 1 * b 2 - a 2 * b 1) * q i + (a 2 * b 0 - a 0 * b 2) * r i

def e1 : Fin 3 → ℚ := ![1, 0, 0]
def e2 : Fin 3 → ℚ := ![0, 1, 0]
def e3 : Fin 3 → ℚ := ![0, 0, 1]

theorem bad_bracket :
    (bk e3 0 e1 e1 (bk e3 0 e1 e2 e3) + bk e3 0 e1 e2 (bk e3 0 e1 e3 e1)
      + bk e3 0 e1 e3 (bk e3 0 e1 e1 e2)) 2 = -1 := by
  simp [bk, e1, e2, e3] <;> norm_num

theorem family_jacobi (k : ℚ) (i : Fin 3) :
    (bk (k • e3) e1 e2 e1 (bk (k • e3) e1 e2 e2 e3) + bk (k • e3) e1 e2 e2 (bk (k • e3) e1 e2 e3 e1)
      + bk (k • e3) e1 e2 e3 (bk (k • e3) e1 e2 e1 e2)) i = 0 := by
  fin_cases i <;> simp [bk, e1, e2, e3] <;> ring

theorem poisson_conserved {V : Type*} [AddCommGroup V] (P : V → V → V)
    (hj : ∀ f g h, P f (P g h) + P g (P h f) + P h (P f g) = 0)
    (hs : ∀ f g, P f g = -P g f) (h0 : ∀ f, P f 0 = 0) (A B H : V)
    (hA : P A H = 0) (hB : P B H = 0) : P H (P A B) = 0 := by
  have h := hj A B H
  have hHA : P H A = 0 := by rw [hs, hA, neg_zero]
  rw [hB, hHA, h0, h0, zero_add, zero_add] at h
  exact h

theorem angular_momentum (x y z px py pz : ℚ) :
    (0 * z - 0 * (-pz)) + (pz * 0 - (-z) * 0) + ((-py) * (-x) - y * px) = x * py - y * px := by
  ring

end WikiPhysics.JacobiIdentity
