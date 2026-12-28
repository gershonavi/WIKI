import Mathlib

/-!
# Birch and Swinnerton-Dyer conjecture — השערת בירץ' וסווינרטון-דייר

This file checks the worked examples of the article. **It does not contain a proof of the conjecture, and does not use one.**
* `multiples_on_curve`: 2P, …, 8P lie on y² + y = x³ − x; `tangent`: the tangent at P meets the curve again at (1, −1).
* `count_37a_mod_5`, `count_32a`: point counts modulo 5, 7, 13, and `euler_factor`: 1/(1 − a/p + 1/p) = p/N.
* `congruent_curve`: a right triangle of area n gives a rational point on y² = x³ − n²x; `area_five`.
* `tunnell_three`, `tunnell_five`: the counts A = B = 4 for 3, A = B = 0 for 5.
* `strong_form_numbers`: the arithmetic ΩR and the ratio 1/8, with the numerical values of the article (computed numerically, not in Lean).

Pure mathematics, so no experimental axiom. **Not checked:** analytic continuation, the values of L, Ω and the heights, the theorems of Gross–Zagier and Kolyvagin.
-/

namespace WikiPhysics.BirchSwinnertonDyerMain

def onCurve (x y : ℚ) : Prop := y ^ 2 + y = x ^ 3 - x

theorem multiples_on_curve : onCurve 0 0 ∧ onCurve 1 0 ∧ onCurve (-1) (-1) ∧ onCurve 2 (-3) ∧ onCurve (1 / 4) (-5 / 8) ∧
    onCurve 6 14 ∧ onCurve (-5 / 9) (8 / 27) ∧ onCurve (21 / 25) (-69 / 125) := by
  unfold onCurve; norm_num

theorem tangent (x : ℚ) : ((-x) ^ 2 + (-x) = x ^ 3 - x) ↔ x ^ 2 * (x - 1) = 0 := by
  constructor <;> intro h <;> linear_combination -h

theorem reflect (y : ℚ) : (-1 - y) ^ 2 + (-1 - y) = y ^ 2 + y := by ring

/-- affine points of 37a modulo 5: 7, so N₅ = 8 and a₅ = −2 -/
theorem count_37a_mod_5 : (Finset.univ.filter (fun z : ZMod 5 × ZMod 5 => z.2 ^ 2 + z.2 = z.1 ^ 3 - z.1)).card = 7 := by decide

/-- affine points of y² = x³ − x modulo 5, 7 and 13 -/
theorem count_32a : (Finset.univ.filter (fun z : ZMod 5 × ZMod 5 => z.2 ^ 2 = z.1 ^ 3 - z.1)).card = 7 ∧
    (Finset.univ.filter (fun z : ZMod 7 × ZMod 7 => z.2 ^ 2 = z.1 ^ 3 - z.1)).card = 7 ∧
    (Finset.univ.filter (fun z : ZMod 13 × ZMod 13 => z.2 ^ 2 = z.1 ^ 3 - z.1)).card = 7 := by decide +kernel

theorem euler_factor (p a N : ℝ) (hp : p ≠ 0) (hN : N ≠ 0) (h : N = p + 1 - a) : 1 / (1 - a / p + 1 / p) = p / N := by
  have e : 1 - a / p + 1 / p = N / p := by rw [h]; first | (field_simp; ring1) | field_simp
  rw [e, one_div_div]

theorem congruent_curve (a b c n : ℚ) (h1 : a ^ 2 + b ^ 2 = c ^ 2) (h2 : a * b = 2 * n) :
    (c * (a ^ 2 - b ^ 2) / 8) ^ 2 = (c ^ 2 / 4) ^ 3 - n ^ 2 * (c ^ 2 / 4) := by
  have hn : n = a * b / 2 := by linarith
  rw [hn]
  have : (c * (a ^ 2 - b ^ 2) / 8) ^ 2 = c ^ 2 * (a ^ 2 - b ^ 2) ^ 2 / 64 := by ring
  rw [this, ← h1]; ring

theorem area_five : (3 / 2 : ℚ) ^ 2 + (20 / 3) ^ 2 = (41 / 6) ^ 2 ∧ (3 / 2 : ℚ) * (20 / 3) / 2 = 5 ∧
    (41 / 12 : ℚ) ^ 2 - 5 = (31 / 12) ^ 2 ∧ (41 / 12 : ℚ) ^ 2 + 5 = (49 / 12) ^ 2 := by norm_num

def tunnell (k n : ℤ) : ℕ :=
  ((Finset.Icc (-3 : ℤ) 3 ×ˢ Finset.Icc (-3 : ℤ) 3 ×ˢ Finset.Icc (-1 : ℤ) 1).filter
    (fun v => 2 * v.1 ^ 2 + v.2.1 ^ 2 + k * v.2.2 ^ 2 = n)).card

theorem tunnell_three : tunnell 8 3 = 4 ∧ tunnell 32 3 = 4 := by decide +kernel

theorem tunnell_five : tunnell 8 5 = 0 ∧ tunnell 32 5 = 0 := by decide +kernel

theorem strong_form_numbers : |(0.655514 : ℝ) / 5.244115 - 1 / 8| < 0.000001 ∧ |(5.986917 : ℝ) * 0.0511114 - 0.3059998| < 0.000001 ∧
    |(4.980425 : ℝ) * 0.15246 - 0.7593165| < 0.0001 := by
  refine ⟨?_, ?_, ?_⟩ <;> (rw [abs_lt]; constructor <;> norm_num)

end WikiPhysics.BirchSwinnertonDyerMain
