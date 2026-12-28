import Mathlib

/-!
# Perturbation theory — תורת ההפרעות

* `quadratic_orders`: for x = 1 − ε/2 + ε²/8 the residual of x² + εx − 1 is of fourth order, exactly ε⁴/64. `quadratic_number`: ε = 0.2.
* `singular_roots`: rescaling x = y/ε turns εx² + x − 1 = 0 into y² + y − ε = 0.
* `cos_cubed`: the identity behind the secular term. `pendulum`: 1 + A²/16 at 30°.
* `two_levels`: the exact ±√(1 + v²) lies between 1 + v²/2 − v⁴/8 and 1 + v²/2.
* `resonance`: Jupiter–Saturn 5:2. `helium`: first order in rydbergs. `stieltjes`: partial sums at g = 0.1 by exact arithmetic.
* Electron moment: with α⁻¹ = 137.035998995 (value used in Aoyama et al. 2018, held fixed here) and the published coefficients, the partial sums of
  order 1, 2, 3 miss the measurement by less than 1.8·10⁻⁶, 1.5·10⁻⁸ and 5.4·10⁻¹¹ (`order_one`, `order_two`, `order_three`), and more than
  1.7·10⁻⁶ at order one. PUBLISHED value (axiom, Fan et al. 2023): a = 0.00115965218059 ± 0.13·10⁻¹².
-/

namespace WikiPhysics.PerturbationTheoryBasics

noncomputable section

theorem quadratic_orders (e : ℝ) : (1 - e / 2 + e ^ 2 / 8) ^ 2 + e * (1 - e / 2 + e ^ 2 / 8) - 1 = e ^ 4 / 64 := by ring

theorem quadratic_number : (0.904987 : ℝ) ^ 2 + 0.2 * 0.904987 - 1 < 0 ∧ (0 : ℝ) < 0.904988 ^ 2 + 0.2 * 0.904988 - 1 := by constructor <;> norm_num

theorem singular_roots (e y : ℝ) (he : e ≠ 0) : e * (y / e) ^ 2 + y / e - 1 = (y ^ 2 + y - e) / e := by
  first | (field_simp; done) | (field_simp; ring)

theorem cos_cubed (s : ℝ) : Real.cos s ^ 3 = 3 / 4 * Real.cos s + 1 / 4 * Real.cos (3 * s) := by
  rw [Real.cos_three_mul]; ring

theorem pendulum : 1.0171 < 1 + (Real.pi / 6) ^ 2 / 16 ∧ 1 + (Real.pi / 6) ^ 2 / 16 < 1.0172 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  constructor <;> nlinarith

theorem two_levels (v : ℝ) (hv : v ^ 2 ≤ 4) : 1 + v ^ 2 / 2 - v ^ 4 / 8 ≤ Real.sqrt (1 + v ^ 2) ∧ Real.sqrt (1 + v ^ 2) ≤ 1 + v ^ 2 / 2 := by
  have h0 := sq_nonneg v
  have h3 : 0 ≤ (v ^ 2) ^ 3 := by positivity
  have h4 : 0 ≤ (v ^ 2) ^ 3 * (4 - v ^ 2) := mul_nonneg h3 (by linarith)
  constructor
  · have k : (1 + v ^ 2 / 2 - v ^ 4 / 8) ^ 2 ≤ 1 + v ^ 2 := by
      have e : (1 + v ^ 2 / 2 - v ^ 4 / 8) ^ 2 = 1 + v ^ 2 - (v ^ 2) ^ 3 / 16 - (v ^ 2) ^ 3 * (4 - v ^ 2) / 64 := by ring
      rw [e]; linarith
    exact le_trans (le_abs_self _) (Real.abs_le_sqrt k)
  · rw [Real.sqrt_le_iff]
    constructor
    · positivity
    · nlinarith [sq_nonneg (v ^ 2)]

theorem resonance : (0.00113 : ℝ) < 5 / 29.457 - 2 / 11.862 ∧ (5 : ℝ) / 29.457 - 2 / 11.862 < 0.00114 := by constructor <;> norm_num

theorem helium : (-8 : ℝ) * 13.6057 + 5 / 4 * 2 * 13.6057 < -74.8 ∧ (-74.9 : ℝ) < -8 * 13.6057 + 5 / 4 * 2 * 13.6057 := by constructor <;> norm_num

/-- size of the n-th term of the divergent series at g = 1/10 -/
def size (n : ℕ) : ℚ := (Nat.factorial n) * (1 / 10) ^ n

theorem stieltjes : size 0 - size 1 + size 2 - size 3 + size 4 = 0.9164 ∧ size 9 < size 8 ∧ size 10 = size 9 ∧ size 10 < size 11 := by
  unfold size
  refine ⟨by norm_num [Nat.factorial], by norm_num [Nat.factorial], by norm_num [Nat.factorial], by norm_num [Nat.factorial]⟩

/-- α/π -/
def x : ℝ := 1 / (137.035998995 * Real.pi)

theorem x_bounds : 0.002322819467 < x ∧ x < 0.002322819468 := by
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  have hp : (0 : ℝ) < 137.035998995 * Real.pi := by linarith
  unfold x
  constructor
  · rw [lt_div_iff₀ hp]; linarith
  · rw [div_lt_iff₀ hp]; linarith

axiom electronMoment : ℝ
axiom electronMoment_bar : |electronMoment - 0.00115965218059| ≤ 0.13e-12

theorem order_one : 1.7e-6 < x / 2 - electronMoment ∧ x / 2 - electronMoment < 1.8e-6 := by
  obtain ⟨a, b⟩ := x_bounds
  have h := abs_le.mp electronMoment_bar
  constructor <;> linarith [h.1, h.2]

theorem order_two : |x / 2 - 0.328478965579 * x ^ 2 - electronMoment| < 1.5e-8 := by
  obtain ⟨a, b⟩ := x_bounds
  have h := abs_le.mp electronMoment_bar
  have l : (0.002322819467 : ℝ) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by norm_num) (le_of_lt a) 2
  have u : x ^ 2 ≤ (0.002322819468 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) (le_of_lt b) 2
  norm_num at l u
  rw [abs_lt]; constructor <;> linarith [h.1, h.2]

theorem order_three : |x / 2 - 0.328478965579 * x ^ 2 + 1.181241456587 * x ^ 3 - electronMoment| < 5.4e-11 := by
  obtain ⟨a, b⟩ := x_bounds
  have h := abs_le.mp electronMoment_bar
  have l : (0.002322819467 : ℝ) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by norm_num) (le_of_lt a) 2
  have u : x ^ 2 ≤ (0.002322819468 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) (le_of_lt b) 2
  have l3 : (0.002322819467 : ℝ) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by norm_num) (le_of_lt a) 3
  have u3 : x ^ 3 ≤ (0.002322819468 : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith) (le_of_lt b) 3
  norm_num at l u l3 u3
  rw [abs_lt]; constructor <;> linarith [h.1, h.2]

/-- the first-order delay k t₀²/6 closes the gap k g t₀³/6 at the speed g t₀ -/
theorem falling_ball (g k t : ℝ) : g * t * (k * t ^ 2 / 6) = k * g * t ^ 3 / 6 := by ring

end

end WikiPhysics.PerturbationTheoryBasics
