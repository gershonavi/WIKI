import Mathlib

/-!
# Galois extension — הרחבת גלואה

General statements (Mathlib): `card_eq_degree`, `normal_separable`, `top_of_tower` (L/K Galois implies L/M Galois).
* `orbit_polynomial`: the four conjugates ±√2 ± √3 give x⁴ − 10x² + 1.
* `eight_gon`: for α⁴ − 4α² + 2 = 0 the element β = (α² − 2)/α is again a root, β² − 2 = −(α² − 2), and applying the rule twice gives −α;
  `not_galois_quartic`: x⁴ − 2x² − 1 has a real root s² = 1 + √2, while the other pair of roots has negative square 1 − √2.
* `cubic_cyclic`: r root of x³ − 3x + 1 implies r² − 2 root; `inseparable`: x² − s² = (x − s)² when 2 = 0.
* `f8`: α, α², α⁴ are the roots of x³ + x + 1; `heptagon`: η² + η + 2 = 0 for η = ζ + ζ² + ζ⁴.
* `hilbert90`: z z' = 1, z ≠ −1 imply (1+z)/(1+z') = z; `pythagoras`: the parametrisation; `five_splits`: x³ − 2 modulo 5.

Pure mathematics, so no experimental axiom. **Not proved here:** the primitive element theorem, Artin's theorem, the infinite correspondence,
Kronecker–Weber and the densities of the figure (counted numerically).
-/

namespace WikiPhysics.GaloisExtensionMain

theorem card_eq_degree (K L : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L] :
    Nat.card (L ≃ₐ[K] L) = Module.finrank K L := IsGalois.card_aut_eq_finrank K L

theorem normal_separable (K L : Type) [Field K] [Field L] [Algebra K L] :
    IsGalois K L ↔ Algebra.IsSeparable K L ∧ Normal K L := isGalois_iff

theorem top_of_tower (K L : Type) [Field K] [Field L] [Algebra K L] [IsGalois K L] (M : IntermediateField K L) : IsGalois M L :=
  inferInstance

theorem orbit_polynomial (x a b : ℝ) (ha : a ^ 2 = 2) (hb : b ^ 2 = 3) :
    (x - (a + b)) * (x + (a + b)) * (x - (a - b)) * (x + (a - b)) = x ^ 4 - 10 * x ^ 2 + 1 := by
  have h1 : (x - (a + b)) * (x + (a + b)) * (x - (a - b)) * (x + (a - b)) =
      x ^ 4 - 2 * (a ^ 2 + b ^ 2) * x ^ 2 + (a ^ 2 - b ^ 2) ^ 2 := by ring
  rw [h1, ha, hb]; ring

theorem eight_gon (a b : ℝ) (ha : a ^ 4 - 4 * a ^ 2 + 2 = 0) (hb : a * b = a ^ 2 - 2) :
    b ^ 2 - 2 = -(a ^ 2 - 2) ∧ b ^ 4 - 4 * b ^ 2 + 2 = 0 ∧ b * (-a) = b ^ 2 - 2 := by
  have h0 : a ≠ 0 := by rintro rfl; norm_num at ha
  have h1 : b ^ 2 - 2 = -(a ^ 2 - 2) := by
    have : a ^ 2 * (b ^ 2 - 2 + (a ^ 2 - 2)) = 0 := by
      linear_combination (a * b + a ^ 2 - 2) * hb + 2 * ha
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h) h0
    · linarith
  refine ⟨h1, ?_, ?_⟩
  · have e : b ^ 2 = 4 - a ^ 2 := by linarith
    linear_combination (b ^ 2 - a ^ 2) * e + ha
  · linear_combination -hb - h1

theorem not_galois_quartic (s : ℝ) (h1 : 1 < s) (x : ℝ) : x ^ 2 ≠ 1 - s := by
  intro h; nlinarith [sq_nonneg x]

theorem quartic_factor (x s : ℝ) (hs : s ^ 2 = 2) : x ^ 4 - 2 * x ^ 2 - 1 = (x ^ 2 - (1 + s)) * (x ^ 2 - (1 - s)) := by
  linear_combination hs

theorem cubic_cyclic (r : ℝ) (h : r ^ 3 - 3 * r + 1 = 0) : (r ^ 2 - 2) ^ 3 - 3 * (r ^ 2 - 2) + 1 = 0 := by
  linear_combination (r ^ 3 - 3 * r - 1) * h

theorem inseparable {R : Type*} [CommRing R] (h2 : (2 : R) = 0) (x s : R) : x ^ 2 - s ^ 2 = (x - s) ^ 2 := by
  linear_combination (s * x - s ^ 2) * h2

theorem f8 {R : Type*} [CommRing R] (h2 : (2 : R) = 0) (a : R) (h : a ^ 3 + a + 1 = 0) :
    (a ^ 2) ^ 3 + a ^ 2 + 1 = 0 ∧ a ^ 4 = a ^ 2 + a ∧ a + a ^ 2 + a ^ 4 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (a ^ 3 + a + 1) * h - (a ^ 4 + a ^ 3 + a) * h2
  · linear_combination a * h - (a ^ 2 + a) * h2
  · linear_combination a * h

theorem heptagon {R : Type*} [CommRing R] (z : R) (h : 1 + z + z ^ 2 + z ^ 3 + z ^ 4 + z ^ 5 + z ^ 6 = 0) :
    (z + z ^ 2 + z ^ 4) ^ 2 + (z + z ^ 2 + z ^ 4) + 2 = 0 := by
  linear_combination (z ^ 2 - z + 2) * h

theorem hilbert90 (z z' : ℂ) (h : z * z' = 1) (h2 : 1 + z' ≠ 0) : (1 + z) / (1 + z') = z := by
  rw [div_eq_iff h2]; linear_combination -h

theorem pythagoras (m n : ℤ) : (m ^ 2 - n ^ 2) ^ 2 + (2 * m * n) ^ 2 = (m ^ 2 + n ^ 2) ^ 2 := by ring

theorem five_splits : ∀ x : ZMod 5, x ^ 3 - 2 = (x - 3) * (x ^ 2 + 3 * x + 4) ∧ x ^ 2 + 3 * x + 4 ≠ 0 := by decide

end WikiPhysics.GaloisExtensionMain
