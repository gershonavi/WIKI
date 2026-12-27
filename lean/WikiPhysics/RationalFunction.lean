import Mathlib

/-!
# Rational function — פונקציה רציונלית

* `division`: (x²−1)/(x−2) = x + 2 + 3/(x−2); `critical_values`: with s² = 3 the values at 2 ± s are 4 ± 2s;
  `missing_values`: no real x ≠ 2 gives the value 4.
* `partial1`, `partial2`, `partial3`: the three decompositions of the article.
* `recurrence`: a₀ = 1, a₁ = 3, a_{n+2} = 3a_{n+1} − 2a_n gives a_n = 2^{n+1} − 1.
* `coefficient_match`: (1 − c₁x − c₂x²) times a truncated series: the coefficient identity behind the theorem.
* `newton_steps`: 1 → 3/2 → 17/12 → 577/408, and |577/408 − √2| < 3·10⁻⁶.
* `pade_values`: 9/13 is within 0.001 of log 2, while the degree-4 Taylor value 7/12 misses it by more than 0.1;
  45/33 is within 0.03 of log 4.
* `pade_equations`: q₁ = 1, q₂ = 1/6 is the only solution of the two linear conditions.
* `circle_param`: ((1−t²)/(1+t²))² + (2t/(1+t²))² = 1.
No experimental axiom: the article is pure mathematics. The general partial-fraction theorem is not proved.
-/

namespace WikiPhysics.RationalFunction

noncomputable section

theorem division (x : ℝ) (h : x - 2 ≠ 0) : (x ^ 2 - 1) / (x - 2) = x + 2 + 3 / (x - 2) := by
  rw [div_eq_iff h, add_mul, div_mul_cancel₀ _ h]; ring

theorem critical_values (s : ℝ) (hs : s ^ 2 = 3) :
    (2 + s) ^ 2 - 1 = (4 + 2 * s) * ((2 + s) - 2) ∧
      (2 - s) ^ 2 - 1 = (4 - 2 * s) * ((2 - s) - 2) := by
  constructor <;> linear_combination (-1 : ℝ) * hs

theorem missing_values (x : ℝ) : x ^ 2 - 1 ≠ 4 * (x - 2) := by
  intro h
  nlinarith [sq_nonneg (x - 2)]

theorem partial1 (x : ℝ) (h1 : x - 1 ≠ 0) (h2 : x + 3 ≠ 0) :
    (3 * x + 5) / ((x - 1) * (x + 3)) = 2 / (x - 1) + 1 / (x + 3) := by
  rw [div_add_div _ _ h1 h2]; congr 1; ring

theorem partial2 (x : ℝ) (h1 : x ≠ 0) (h2 : x + 1 ≠ 0) :
    1 / (x ^ 2 * (x + 1)) = 1 / x ^ 2 - 1 / x + 1 / (x + 1) := by
  rw [div_sub_div _ _ (pow_ne_zero 2 h1) h1,
    div_add_div _ _ (mul_ne_zero (pow_ne_zero 2 h1) h1) h2,
    div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 h1) h2)
      (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 h1) h1) h2)]
  ring

theorem partial3 (x : ℝ) (h1 : x ≠ 0) :
    1 / (x * (x ^ 2 + 1)) = 1 / x - x / (x ^ 2 + 1) := by
  have h2 : x ^ 2 + 1 ≠ 0 := by positivity
  rw [div_sub_div _ _ h1 h2]; congr 1; ring

theorem recurrence (a : ℕ → ℤ) (h0 : a 0 = 1) (h1 : a 1 = 3)
    (h : ∀ n, a (n + 2) = 3 * a (n + 1) - 2 * a n) (n : ℕ) :
    a n = 2 ^ (n + 1) - 1 ∧ a (n + 1) = 2 ^ (n + 2) - 1 := by
  induction n with
  | zero => constructor <;> simp [h0, h1]
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    rw [h n, ih.1, ih.2]; ring

theorem coefficient_match (c1 c2 a0 a1 a2 x : ℝ) :
    (1 - c1 * x - c2 * x ^ 2) * (a0 + a1 * x + a2 * x ^ 2)
      = a0 + (a1 - c1 * a0) * x + (a2 - c1 * a1 - c2 * a0) * x ^ 2
        - (c1 * a2 + c2 * a1) * x ^ 3 - c2 * a2 * x ^ 4 := by ring

def newton (x : ℝ) : ℝ := (x ^ 2 + 2) / (2 * x)

theorem newton_steps :
    newton 1 = 3 / 2 ∧ newton (3 / 2) = 17 / 12 ∧ newton (17 / 12) = 577 / 408 ∧
      |577 / 408 - Real.sqrt 2| < 3 / 1000000 := by
  have s1 : (1.4142135 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have s2 : Real.sqrt 2 < 1.4142136 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  unfold newton
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  rw [abs_lt]; constructor <;> linarith

def pade (x : ℝ) : ℝ := (6 * x + 3 * x ^ 2) / (6 + 6 * x + x ^ 2)

theorem pade_equations (q1 q2 : ℝ) (h1 : 1 / 3 - q1 / 2 + q2 = 0) (h2 : -(1 / 4) + q1 / 3 - q2 / 2 = 0) :
    q1 = 1 ∧ q2 = 1 / 6 := by
  constructor <;> linarith

theorem pade_values :
    pade 1 = 9 / 13 ∧ |pade 1 - Real.log 2| < 0.001 ∧
      0.1 < Real.log 2 - (1 - 1 / 2 + 1 / 3 - 1 / 4) ∧
      pade 3 = 45 / 33 ∧ |pade 3 - Real.log 4| < 0.03 := by
  have a := Real.log_two_gt_d9
  have b := Real.log_two_lt_d9
  have e1 : pade 1 = 9 / 13 := by unfold pade; norm_num
  have e3 : pade 3 = 45 / 33 := by unfold pade; norm_num
  have l4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  refine ⟨e1, ?_, by linarith, e3, ?_⟩
  · rw [e1, abs_lt]; constructor <;> linarith
  · rw [e3, l4, abs_lt]; constructor <;> linarith

theorem circle_param (t : ℝ) :
    ((1 - t ^ 2) / (1 + t ^ 2)) ^ 2 + (2 * t / (1 + t ^ 2)) ^ 2 = 1 := by
  have h : (1 + t ^ 2) ≠ 0 := by positivity
  rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 h)]; ring

end

end WikiPhysics.RationalFunction
