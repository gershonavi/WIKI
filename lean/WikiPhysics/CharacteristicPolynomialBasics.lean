import Mathlib

/-!
# Characteristic polynomial — פולינום אופייני

No experimental axiom: pure algebra.

* `cayley_hamilton`: from Mathlib, for every square matrix over a commutative ring.
* `cayley_hamilton_two`: the same for 2×2 written out entry by entry. `discriminant_symmetric`: for b = c the discriminant is not negative.
* `similar`: PAP⁻¹ has the same characteristic polynomial (Mathlib determinant rules).
* `string_factor`, `string_roots`, `newton_identities`: the 3×3 example. `boost`: roots e^φ, e^{−φ} from their sum and product; `doppler`: v = 0.6c gives 2.
* `fibonacci_power`: A¹⁰ = 55A + 34I for A = (1 1; 1 0). `butadiene`: x⁴ − 3x² + 1 = (x² − x − 1)(x² + x − 1).
* `stability_border`: iω is a root of λ³ + aλ² + bλ + c iff c = aω² and ω(b − ω²) = 0; `marginal`: K = 6. `triangle_graph`.
* `gap`: the two levels are never closer than 2|V|.
-/

namespace WikiPhysics.CharacteristicPolynomialBasics

open Matrix

theorem cayley_hamilton {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R] (A : Matrix n n R) :
    Polynomial.aeval A A.charpoly = 0 := Matrix.aeval_self_charpoly A

theorem cayley_hamilton_two (a b c d : ℝ) :
    (a * a + b * c) - (a + d) * a + (a * d - b * c) = 0 ∧ (a * b + b * d) - (a + d) * b = 0 ∧
      (c * a + d * c) - (a + d) * c = 0 ∧ (c * b + d * d) - (a + d) * d + (a * d - b * c) = 0 := by
  refine ⟨by ring, by ring, by ring, by ring⟩

theorem discriminant_symmetric (a b d : ℝ) : 0 ≤ (a + d) ^ 2 - 4 * (a * d - b * b) := by nlinarith [sq_nonneg (a - d), sq_nonneg b]

theorem similar {n : Type*} [Fintype n] [DecidableEq n] (A P Q : Matrix n n ℝ) (x : ℝ) (h : P * Q = 1) :
    (P * (x • (1 : Matrix n n ℝ) - A) * Q).det = (x • (1 : Matrix n n ℝ) - A).det := by
  have hd : P.det * Q.det = 1 := by rw [← Matrix.det_mul, h, Matrix.det_one]
  rw [Matrix.det_mul, Matrix.det_mul]
  linear_combination (x • (1 : Matrix n n ℝ) - A).det * hd

theorem string_factor (x : ℝ) : x ^ 3 - 6 * x ^ 2 + 10 * x - 4 = (x - 2) * (x ^ 2 - 4 * x + 2) := by ring

theorem string_roots : ((2 + Real.sqrt 2) ^ 2 - 4 * (2 + Real.sqrt 2) + 2 = 0) ∧ ((2 - Real.sqrt 2) ^ 2 - 4 * (2 - Real.sqrt 2) + 2 = 0) := by
  have h : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  constructor <;> nlinarith

/-- c₂ and c₃ from the traces 6, 16, 48 -/
theorem newton_identities : ((6 : ℝ) * 6 - 16) / 2 = 10 ∧ ((10 : ℝ) * 6 - 6 * 16 + 48) / 3 = 4 := by constructor <;> norm_num

theorem boost (f : ℝ) : Real.exp f + Real.exp (-f) = 2 * Real.cosh f ∧ Real.exp f * Real.exp (-f) = 1 := by
  constructor
  · rw [Real.cosh_eq]; ring
  · rw [← Real.exp_add]; simp

theorem doppler : ((1 : ℝ) + 0.6) / (1 - 0.6) = 2 ^ 2 := by norm_num

theorem fibonacci_power : (!![1, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ) ^ 10 = !![89, 55; 55, 34] := by
  first | decide | (decide +kernel) | (norm_num [pow_succ, Matrix.mul_fin_two]; done) | (ext i j; fin_cases i <;> fin_cases j <;> rfl)

theorem fibonacci_combination : (55 : ℤ) * 1 + 34 = 89 ∧ (55 : ℤ) * 1 = 55 ∧ (55 : ℤ) * 0 + 34 = 34 := by refine ⟨by norm_num, by norm_num, by norm_num⟩

theorem butadiene (x : ℝ) : x ^ 4 - 3 * x ^ 2 + 1 = (x ^ 2 - x - 1) * (x ^ 2 + x - 1) := by ring

theorem butadiene_energy : (4.47 : ℝ) < 2 * (1.618 + 0.618) ∧ (2 : ℝ) * (1.618 + 0.618) < 4.48 := by constructor <;> norm_num

/-- real and imaginary parts of the polynomial at iω -/
theorem stability_border (a b c w : ℝ) (hw : w ≠ 0) (re : c - a * w ^ 2 = 0) (im : w * (b - w ^ 2) = 0) : c = a * b ∧ w ^ 2 = b := by
  have h := (mul_eq_zero.mp im).resolve_left hw
  have h2 : w ^ 2 = b := by linarith
  refine ⟨?_, h2⟩
  rw [← h2]; linarith

theorem marginal (x : ℝ) : x ^ 3 + 2 * x ^ 2 + 3 * x + 6 = (x + 2) * (x ^ 2 + 3) := by ring

theorem triangle_graph (x : ℝ) : x ^ 3 - 3 * x - 2 = (x - 2) * (x + 1) ^ 2 := by ring

theorem gap (E1 E2 V : ℝ) : 2 * |V| ≤ 2 * Real.sqrt (((E1 - E2) / 2) ^ 2 + V ^ 2) := by
  have k : V ^ 2 ≤ ((E1 - E2) / 2) ^ 2 + V ^ 2 := by nlinarith [sq_nonneg ((E1 - E2) / 2)]
  linarith [Real.abs_le_sqrt k]

end WikiPhysics.CharacteristicPolynomialBasics
