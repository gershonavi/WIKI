import Mathlib

/-!
# Algebraic number field — שדה מספרים

The running example is the cubic field of f = x³ − x − 1, with t a root (t³ = t + 1).

* `no_root_mod_two`: f has no root modulo 2, hence no integer (and so no rational) root.
* `powers`, `inverse_of_t_sub_two`: t⁴, t⁵ and (t − 2)(t² + 2t + 3) = −5.
* `primitive_element`: with a² = 2, b² = 3 and g = a + b, g³ − 9g = 2a.
* `mult_matrix`, `trace_form_det`: the multiplication matrix satisfies M³ = M + 1, has determinant 1 and trace 0; the trace form has determinant −23.
* `squarefree_index`: −23 = m² D for integers forces m² = 1, so ℤ[t] is the full ring of integers.
* `mod_5`, `mod_23`, `mod_59`: the factorizations of f in any ring where 5, 23, 59 vanish; `no_root_mod_3`.
* `ramified_23`: (t − 3)(3t² − 1)² = −23 t.
* `dedekind_two_values`: among three elements of ZMod 2 two are equal, the reason that Dedekind's field has no power basis.
* `lattice_cell`, `minkowski`: (4/π)(6/27)√23 < 2, so the class number of the field is 1 (given Minkowski's theorem).
* `hensel`, `form_59`, `product_formula`.

Pure mathematics, so there is no experimental axiom. **Not proved here:** Minkowski's theorem, the Dedekind–Kummer theorem, Chebotarev's theorem,
Siegel's theorem on the smallest Pisot number, the class number formula and the numerical counts of ideals, primes and fields.
-/

namespace WikiPhysics.AlgebraicNumberFieldBasics

theorem no_root_mod_two : ∀ x : ZMod 2, x ^ 3 - x - 1 ≠ 0 := by decide

theorem no_root_mod_3 : ∀ x : ZMod 3, x ^ 3 - x - 1 ≠ 0 := by decide

theorem no_integer_root (x : ℤ) : x ^ 3 - x - 1 ≠ 0 := by
  intro h
  have h2 : ((x ^ 3 - x - 1 : ℤ) : ZMod 2) = 0 := by rw [h]; rfl
  push_cast at h2
  exact no_root_mod_two _ h2

theorem powers {R : Type*} [CommRing R] (t : R) (h : t ^ 3 = t + 1) : t ^ 4 = t ^ 2 + t ∧ t ^ 5 = t ^ 2 + t + 1 := by
  constructor
  · linear_combination t * h
  · linear_combination (t ^ 2 + 1) * h

theorem inverse_of_t_sub_two {R : Type*} [CommRing R] (t : R) (h : t ^ 3 = t + 1) :
    (t - 2) * (t ^ 2 + 2 * t + 3) = -5 := by linear_combination h

theorem primitive_element {R : Type*} [CommRing R] (a b : R) (ha : a ^ 2 = 2) (hb : b ^ 2 = 3) :
    (a + b) ^ 3 - 9 * (a + b) = 2 * a := by
  linear_combination (a + 3 * b) * ha + (3 * a + b) * hb

def M : Matrix (Fin 3) (Fin 3) ℤ := !![0, 0, 1; 1, 0, 1; 0, 1, 0]

theorem mult_matrix : M * M * M = M + 1 := by
  unfold M
  first
    | decide
    | (ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three])

theorem mult_matrix_det : M.det = 1 := by
  unfold M
  first
    | (simp [Matrix.det_fin_three]; done)
    | (norm_num [Matrix.det_fin_three]; done)
    | decide

theorem trace_form_det : (!![3, 0, 2; 0, 2, 3; 2, 3, 2] : Matrix (Fin 3) (Fin 3) ℤ).det = -23 := by
  first
    | (simp [Matrix.det_fin_three]; done)
    | (norm_num [Matrix.det_fin_three]; done)
    | decide

theorem squarefree_index (m D : ℤ) (h : -23 = m ^ 2 * D) : m ^ 2 = 1 := by
  have hm0 : 0 < m ^ 2 := by
    rcases eq_or_ne m 0 with h0 | h0
    · subst h0; norm_num at h
    · positivity
  have hd : m ^ 2 ∣ 23 := ⟨-D, by linarith⟩
  have hle : m ^ 2 ≤ 23 := Int.le_of_dvd (by norm_num) hd
  have h1 : m < 5 := by nlinarith
  have h2 : -5 < m := by nlinarith
  interval_cases m <;> first | omega | (norm_num at h ⊢ <;> omega) | (norm_num at h ⊢)

theorem mod_5 {R : Type*} [CommRing R] (h : (5 : R) = 0) (x : R) :
    x ^ 3 - x - 1 = (x - 2) * (x ^ 2 + 2 * x + 3) := by linear_combination h

theorem mod_23 {R : Type*} [CommRing R] (h : (23 : R) = 0) (x : R) :
    x ^ 3 - x - 1 = (x - 3) * (x - 10) ^ 2 := by linear_combination (x ^ 2 - 7 * x + 13) * h

theorem mod_59 {R : Type*} [CommRing R] (h : (59 : R) = 0) (x : R) :
    x ^ 3 - x - 1 = (x - 4) * (x - 13) * (x - 42) := by linear_combination (x ^ 2 - 13 * x + 37) * h

theorem ramified_23 {R : Type*} [CommRing R] (t : R) (h : t ^ 3 = t + 1) :
    (t - 3) * (3 * t ^ 2 - 1) ^ 2 = -23 * t := by
  linear_combination (9 * t ^ 2 - 27 * t + 3) * h

theorem dedekind_two_values : ∀ a b c : ZMod 2, a = b ∨ b = c ∨ a = c := by decide

theorem lattice_cell (s : ℝ) (h : s ^ 2 = 2) : (1 * (-s) - s * 1) ^ 2 = 8 := by linear_combination 4 * h

theorem minkowski : 4 / Real.pi * (6 / 27) * Real.sqrt 23 < 2 := by
  have p1 := Real.pi_gt_d4
  have s2 : Real.sqrt 23 < (4.8 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have e : 4 / Real.pi * (6 / 27) * Real.sqrt 23 = (24 / 27 * Real.sqrt 23) / Real.pi := by ring
  rw [e, div_lt_iff₀ Real.pi_pos]
  linarith

theorem hensel : (22 : ℤ) ^ 3 - 22 - 1 = 125 * 85 ∧ (3 : ℤ) * 2 ^ 2 - 1 = 11 := by norm_num

theorem form_59 : (5 : ℤ) ^ 2 + 5 * 2 + 6 * 2 ^ 2 = 59 := by norm_num

theorem product_formula : |(0.675282 : ℝ) * 7.404314 * (1 / 5) - 1| < 0.00001 := by
  rw [abs_lt]; constructor <;> norm_num

end WikiPhysics.AlgebraicNumberFieldBasics
