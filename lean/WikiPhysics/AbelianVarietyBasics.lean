import Mathlib

/-!
# Abelian variety — יריעה אבלית

Checks of the worked examples in the article.

* `chord_example`: the line y = x + 1 meets y² = x³ + 1 exactly at x = 0, 2, −1.
* `riemann_form_dim_one`: for Im τ ≠ 0, E(1, τ) = Im(1·conj τ)/Im τ = −1, and E(τ, τ) = 0; so the form
  z·conj w / Im τ is integral on ℤ + τℤ.
* `riemann_positive`: z·conj z / Im τ is a positive real for z ≠ 0, Im τ > 0.
* `points_E7`, `points_C7`: the affine curves v² = u³ + 1 and y² = x⁶ + 1 over ℤ/7 have 11 and 14 points
  (12 and 16 with the points at infinity); this is a full enumeration.
* `splitting_count`: t = 8 − 12 = −4, 8 − 2t = 16, 12² = 144.
* `second_map`: (1/x², y/x³) maps y² = x⁶ + 1 to v² = u³ + 1.
* `weil_bound`: 144 < (√7 + 1)⁴ < 177.
* `torsion_counts`, `moduli_counts`: 3² = 9, 2⁴ = 16 and the parameter counts for g = 1, …, 4.

Not formalised: the general theorems (rigidity, Riemann's criterion, Mordell–Weil, Weil's theorem).
No experimental axiom: this is pure mathematics.
-/

namespace WikiPhysics.AbelianVarietyBasics

theorem chord_example (x : ℝ) :
    (x + 1) ^ 2 = x ^ 3 + 1 ↔ x = 0 ∨ x = 2 ∨ x = -1 := by
  constructor
  · intro h
    have h1 : x * ((x - 2) * (x + 1)) = 0 := by linarith [h, (by ring : x * ((x - 2) * (x + 1)) = x ^ 3 + 1 - (x + 1) ^ 2)]
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact Or.inl h2
    · rcases mul_eq_zero.mp h2 with h3 | h3
      · right; left; linarith
      · right; right; linarith
  · rintro (h | h | h) <;> subst h <;> norm_num

theorem riemann_form_dim_one (τ : ℂ) (h : τ.im ≠ 0) :
    (1 * (starRingEnd ℂ) τ).im / τ.im = -1 ∧ (τ * (starRingEnd ℂ) τ).im / τ.im = 0 := by
  constructor
  · rw [one_mul, Complex.conj_im]
    field_simp
  · rw [Complex.mul_conj, Complex.ofReal_im, zero_div]

theorem riemann_positive (z τ : ℂ) (hz : z ≠ 0) (h : 0 < τ.im) :
    0 < Complex.normSq z / τ.im :=
  div_pos (Complex.normSq_pos.mpr hz) h

set_option maxRecDepth 20000 in
theorem points_E7 :
    (Finset.univ.filter (fun p : ZMod 7 × ZMod 7 => p.2 ^ 2 = p.1 ^ 3 + 1)).card = 11 := by
  decide

set_option maxRecDepth 20000 in
theorem points_C7 :
    (Finset.univ.filter (fun p : ZMod 7 × ZMod 7 => p.2 ^ 2 = p.1 ^ 6 + 1)).card = 14 := by
  decide

theorem splitting_count :
    (7 + 1 - 12 : ℤ) = -4 ∧ (7 + 1 - 2 * (-4) : ℤ) = 16 ∧ (12 : ℤ) ^ 2 = 144 := by
  norm_num

theorem second_map (x y : ℝ) (hx : x ≠ 0) (h : y ^ 2 = x ^ 6 + 1) :
    (y / x ^ 3) ^ 2 = (1 / x ^ 2) ^ 3 + 1 := by
  have h6 : x ^ 6 ≠ 0 := pow_ne_zero 6 hx
  have e1 : (y / x ^ 3) ^ 2 = y ^ 2 / x ^ 6 := by rw [div_pow]; ring_nf
  have e2 : (1 / x ^ 2) ^ 3 = 1 / x ^ 6 := by rw [div_pow]; ring_nf
  rw [e1, e2, h, add_div, div_self h6]
  ring

theorem weil_bound :
    (144 : ℝ) < (Real.sqrt 7 + 1) ^ 4 ∧ (Real.sqrt 7 + 1) ^ 4 < 177 := by
  have s1 : (2.6457 : ℝ) < Real.sqrt 7 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have s2 : Real.sqrt 7 < 2.6458 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hp : (0 : ℝ) ≤ Real.sqrt 7 + 1 := by positivity
  constructor
  · calc (144 : ℝ) < (3.6457 : ℝ) ^ 4 := by norm_num
      _ ≤ (Real.sqrt 7 + 1) ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
  · calc (Real.sqrt 7 + 1) ^ 4 ≤ (3.6458 : ℝ) ^ 4 := pow_le_pow_left₀ hp (by linarith) 4
      _ < 177 := by norm_num

theorem torsion_counts : 3 ^ (2 * 1) = 9 ∧ 2 ^ (2 * 2) = 16 := by norm_num

theorem moduli_counts :
    (2 ^ 2 = 4 ∧ 2 * 3 / 2 = 3 ∧ 3 * 2 - 3 = 3) ∧ (3 ^ 2 = 9 ∧ 3 * 4 / 2 = 6 ∧ 3 * 3 - 3 = 6) ∧
      (4 ^ 2 = 16 ∧ 4 * 5 / 2 = 10 ∧ 3 * 4 - 3 = 9) := by norm_num

end WikiPhysics.AbelianVarietyBasics
