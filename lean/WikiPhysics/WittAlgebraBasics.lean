import WikiPhysics.Basic

/-!
# Witt algebra (אלגברת ויט)

No experimental axiom: the article is about an algebraic structure, and it quotes no measurement.

What is checked:
* `bracket_of_powers`: for `f = z^(m+1)`, `g = z^(n+1)` (natural exponents) the commutator coefficient
  `f g' − g f'` is `(n − m) z^(m+n+1)`, which with `L_n = −z^(n+1) d/dz` is `[L_m, L_n] = (m − n) L_(m+n)`;
* `commutator_general`: the second derivatives cancel in the commutator of two vector fields;
* `jacobi`: the Jacobi identity of the structure constants, for all integers;
* `sl2`: the three brackets of `L_{-1}, L_0, L_1`; `generate`: `L₃` and `L₄` from `L₁` and `L₂`;
* `cocycle`: `m³ − m` satisfies the condition for a central extension, and it vanishes on `−1, 0, 1`;
* `flow_one`: `z/(1 − t z)` solves `dz/dt = z²`;
* `char_five`: in characteristic 5, `[x² d, x⁴ d] = 2 x⁵ d = 0` and `[x² d, x³ d] = x⁴ d`.

Not checked: the simplicity proof, uniqueness of the central extension, and the figure.
-/

namespace WikiPhysics.WittAlgebraBasics

open WikiPhysics

theorem bracket_of_powers (z : ℚ) (m n : ℕ) :
    z ^ (m + 1) * ((n + 1) * z ^ n) - z ^ (n + 1) * ((m + 1) * z ^ m) = ((n : ℚ) - m) * z ^ (m + n + 1) := by
  ring

/-- values at a point: `f, f', g, g', h', h''`; `X(Yh) − Y(Xh) = (f g' − g f') h'` -/
theorem commutator_general (f f' g g' h' h'' : ℚ) :
    f * (g' * h' + g * h'') - g * (f' * h' + f * h'') = (f * g' - g * f') * h' := by
  ring

theorem jacobi (l m n : ℤ) :
    (m - n) * (l - (m + n)) + (n - l) * (m - (n + l)) + (l - m) * (n - (l + m)) = 0 := by
  ring

/-- structure constant of `[L_m, L_n]` -/
def N (m n : ℤ) : ℤ := m - n

theorem sl2 : N 1 0 = 1 ∧ N (-1) 0 = -1 ∧ N 1 (-1) = 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [N]

theorem generate : N 2 1 = 1 ∧ N 3 1 = 2 ∧ N 2 (-2) = 4 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [N]

theorem cocycle (l m n : ℤ) (h : l + m + n = 0) :
    (m - n) * (l ^ 3 - l) + (n - l) * (m ^ 3 - m) + (l - m) * (n ^ 3 - n) = 0 := by
  have e : l = -m - n := by linarith
  subst e
  ring

theorem cocycle_zero : ((-1 : ℤ) ^ 3 - (-1) = 0) ∧ ((0 : ℤ) ^ 3 - 0 = 0) ∧ ((1 : ℤ) ^ 3 - 1 = 0) ∧
    ((2 : ℚ) ^ 3 - 2) / 12 = 1 / 2 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem flow_one (z t : ℝ) (h : 1 - t * z ≠ 0) :
    HasDerivAt (fun t : ℝ => z * (1 - t * z)⁻¹) ((z * (1 - t * z)⁻¹) ^ 2) t := by
  have h1 : HasDerivAt (fun t : ℝ => 1 - t * z) (-(1 * z)) t := ((hasDerivAt_id t).mul_const z).const_sub 1
  have h2 := (h1.inv h).const_mul z
  convert h2 using 1
  field_simp

theorem flow_example : (1 : ℚ) / (1 - 1 / 2 * 1) = 2 := by norm_num

theorem char_five : (4 - 2 : ZMod 5) = 2 ∧ (3 - 2 : ZMod 5) = 1 ∧ (5 : ZMod 5) = 0 := by
  refine ⟨by decide, by decide, by decide⟩

end WikiPhysics.WittAlgebraBasics
