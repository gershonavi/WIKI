import WikiPhysics.Basic

/-!
# Wick's theorem (משפט ויק)

No experimental axiom: the article is about an algebraic identity.

Proved:
* `parts`: `(x³ e^{-x²/2})' = 3x² e^{-x²/2} - x⁴ e^{-x²/2}`, the integration by parts behind `⟨x⁴⟩ = 3⟨x²⟩`;
* `pairings`: the numbers of pairings 1, 3, 15, 105 equal `(2n)!/(2ⁿ n!)`;
* `four_operators`: in any ring with `a b - b a = 1`, `a a b b = b b a a + 4 b a + 2` (the worked example, with
  `b = a†`), checked against the number form `N² + 3N + 2`;
* `isserlis_example`: `1 + 2·0.6² = 1.72`; `symmetry_factors`: 3/24 = 1/8, 12/24 = 1/2, 3 + 12 = 15;
* `fermion_vacuum`: for `a b + b a = 1` and `a a = 0`: `a b a b = a b`.

Not proved: the theorem for an arbitrary number of operators, and its time-ordered version for fields.
* `generating_function`: completing the square, and the j⁴ coefficient gives 3G². `thermal_pairs`: 2z²/(1−z)² = 2n² for z = n/(n+1) (the geometric sum is not proved). `oscillator_shift`: λ/24 · 3/(4ω²) = λ/(32ω²). `fermion_bunching`: the two pairings cancel.
-/

namespace WikiPhysics.WickTheorem

open Real

theorem parts (x : ℝ) :
    HasDerivAt (fun x => x ^ 3 * exp (-x ^ 2 / 2)) (3 * (x ^ 2 * exp (-x ^ 2 / 2)) - x ^ 4 * exp (-x ^ 2 / 2)) x := by
  have h0 : HasDerivAt (fun x : ℝ => -x ^ 2 / 2) (-x) x := by
    have h := ((hasDerivAt_pow 2 x).neg).div_const 2
    convert h using 1
    norm_num
    ring
  have h1 := (hasDerivAt_pow 3 x).mul h0.exp
  convert h1 using 1
  norm_num
  ring

theorem pairings : Nat.factorial 2 / (2 ^ 1 * Nat.factorial 1) = 1 ∧ Nat.factorial 4 / (2 ^ 2 * Nat.factorial 2) = 3 ∧
    Nat.factorial 6 / (2 ^ 3 * Nat.factorial 3) = 15 ∧ Nat.factorial 8 / (2 ^ 4 * Nat.factorial 4) = 105 := by
  decide

/-- `b` is the creation operator -/
theorem four_operators {R : Type*} [Ring R] (a b : R) (h : a * b = b * a + 1) :
    a * a * b * b = b * b * a * a + 4 * (b * a) + 2 := by
  have h1 : a * (b * b) = b * b * a + 2 * b := by
    calc a * (b * b) = (a * b) * b := by noncomm_ring
      _ = (b * a + 1) * b := by rw [h]
      _ = b * (a * b) + b := by noncomm_ring
      _ = b * (b * a + 1) + b := by rw [h]
      _ = b * b * a + 2 * b := by noncomm_ring
  calc a * a * b * b = a * (a * (b * b)) := by noncomm_ring
    _ = a * (b * b * a + 2 * b) := by rw [h1]
    _ = (a * (b * b)) * a + 2 * (a * b) := by noncomm_ring
    _ = (b * b * a + 2 * b) * a + 2 * (b * a + 1) := by rw [h1, h]
    _ = (b * b * a + 2 * b) * a + (2 * (b * a) + 2) := by rw [mul_add, mul_one]
    _ = b * b * a * a + 4 * (b * a) + 2 := by noncomm_ring

theorem number_form (N : ℝ) : N * (N - 1) + 4 * N + 2 = (N + 1) ^ 2 + (N + 1) := by ring

theorem isserlis_example : (1 * 1 + 0.6 * 0.6 + 0.6 * 0.6 : ℝ) = 1.72 := by norm_num

theorem symmetry_factors : (3 / 24 : ℚ) = 1 / 8 ∧ (12 / 24 : ℚ) = 1 / 2 ∧ 3 + 12 = 15 ∧ 2 * 2 * 2 = 8 := by norm_num

theorem fermion_vacuum {R : Type*} [Ring R] (a b : R) (h : a * b = 1 - b * a) (h2 : a * a = 0) :
    a * b * (a * b) = a * b := by
  calc a * b * (a * b) = (1 - b * a) * (a * b) := by rw [← h]
    _ = a * b - b * (a * a) * b := by noncomm_ring
    _ = a * b := by rw [h2]; noncomm_ring

theorem generating_function (j x G : ℝ) (hG : G ≠ 0) : j * x - x ^ 2 / (2 * G) = -((x - G * j) ^ 2 / (2 * G)) + G * j ^ 2 / 2 := by
  field_simp
  ring

theorem fourth_from_generating (G m4 : ℝ) (h : m4 / 24 = 1 / 2 * (G / 2) ^ 2) : m4 = 3 * G ^ 2 := by linarith

theorem thermal_pairs (n : ℝ) (hn : 0 ≤ n) : 2 * (n / (n + 1)) ^ 2 / (1 - n / (n + 1)) ^ 2 = 2 * n ^ 2 := by
  have h : n + 1 ≠ 0 := by positivity
  have e : 1 - n / (n + 1) = 1 / (n + 1) := by
    rw [eq_div_iff h, sub_mul, div_mul_cancel₀ _ h]; ring
  rw [e, div_pow, div_pow]
  field_simp

theorem oscillator_shift (l w : ℝ) (hw : w ≠ 0) : l / 24 * (3 * (1 / (2 * w)) ^ 2) = l / (32 * w ^ 2) := by
  first | (field_simp; done) | (field_simp; ring) | (field_simp; norm_num)

theorem fermion_bunching (n : ℝ) : n * n - n * n = 0 := by ring


end WikiPhysics.WickTheorem
