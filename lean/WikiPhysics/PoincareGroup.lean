import Mathlib

/-!
# Poincaré group — חבורת פואנקרה

* `composition`, `translations_normal`: the product rule and Λ T_a Λ⁻¹ = T_{Λa}, for linear maps on any space.
* `order_matters`: the numbers (1.25, −0.75) and (1, 0).
* `K`, `H`, `P`: the 3 × 3 generators in the (ct, x) plane; `comm_KH`, `comm_KP`, `comm_HP`: their commutators.
* `casimir`: [K, H² − P²] = 0 in any associative algebra with [K,H] = P, [K,P] = H, [H,P] = 0.
* `interval_invariant`: a boost with γ²(1 − β²) = 1 preserves t² − x².
* `pion_angle`: cos θ for the two-photon example; `det_X`: det X = t² − x² − y² − z²; `boost_speed`: (4 − 1)/(4 + 1) = 0.6.
* `dimension`: 16 − 10 + 4 = 10.

No experimental axiom: the content is group theory; 135 MeV and 200 MeV are inputs of an example.
**Not checked:** Wigner's classification, the double cover, Noether's theorem.
-/

namespace WikiPhysics.PoincareGroup

open Matrix

noncomputable section

theorem composition {V : Type*} [AddCommGroup V] [Module ℝ V] (A B : V →ₗ[ℝ] V) (a b x : V) :
    B (A x + a) + b = (B.comp A) x + (B a + b) := by
  rw [map_add, LinearMap.comp_apply, add_assoc]

theorem translations_normal {V : Type*} [AddCommGroup V] [Module ℝ V] (A : V ≃ₗ[ℝ] V) (a x : V) :
    A (A.symm x + a) = x + A a := by
  rw [map_add, LinearEquiv.apply_symm_apply]

theorem order_matters : (1.25 : ℝ) * (1 - 0.6 * 0) = 1.25 ∧ (1.25 : ℝ) * (0 - 0.6 * 1) = -0.75 ∧
    (1.25 : ℝ) ^ 2 * (1 - 0.6 ^ 2) = 1 ∧ (1.25 : ℝ) ^ 2 - 0.75 ^ 2 = 1 := by norm_num

def K : Matrix (Fin 3) (Fin 3) ℤ := !![0, 1, 0; 1, 0, 0; 0, 0, 0]
def H : Matrix (Fin 3) (Fin 3) ℤ := !![0, 0, 1; 0, 0, 0; 0, 0, 0]
def P : Matrix (Fin 3) (Fin 3) ℤ := !![0, 0, 0; 0, 0, 1; 0, 0, 0]

theorem comm_KH : K * H - H * K = P := by decide

theorem comm_KP : K * P - P * K = H := by decide

theorem comm_HP : H * P - P * H = 0 := by decide

theorem casimir {A : Type*} [Ring A] (k h p : A) (h1 : k * h - h * k = p) (h2 : k * p - p * k = h) :
    k * (h * h - p * p) - (h * h - p * p) * k = 0 := by
  have e1 : k * (h * h) - h * h * k = (k * h - h * k) * h + h * (k * h - h * k) := by noncomm_ring
  have e2 : k * (p * p) - p * p * k = (k * p - p * k) * p + p * (k * p - p * k) := by noncomm_ring
  have e3 : k * (h * h - p * p) - (h * h - p * p) * k = (k * (h * h) - h * h * k) - (k * (p * p) - p * p * k) := by noncomm_ring
  rw [e3, e1, e2, h1, h2]; abel

theorem interval_invariant (g b t x : ℝ) (h : g ^ 2 * (1 - b ^ 2) = 1) :
    (g * (t - b * x)) ^ 2 - (g * (x - b * t)) ^ 2 = t ^ 2 - x ^ 2 := by
  linear_combination (t ^ 2 - x ^ 2) * h

theorem pion_angle : |1 - 135 ^ 2 / (2 * 200 ^ 2) - (0.772 : ℝ)| < 0.001 := by
  rw [abs_lt]; constructor <;> norm_num

theorem det_X (t x y z : ℂ) :
    Matrix.det !![t + z, x - Complex.I * y; x + Complex.I * y, t - z] = t ^ 2 - x ^ 2 - y ^ 2 - z ^ 2 := by
  rw [Matrix.det_fin_two_of]
  linear_combination y ^ 2 * Complex.I_sq

theorem boost_speed : ((4 : ℚ) - 1) / (4 + 1) = 0.6 := by norm_num

theorem dimension : 16 - 4 * 5 / 2 + 4 = 10 := by norm_num

end

end WikiPhysics.PoincareGroup
