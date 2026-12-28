import WikiPhysics.Basic

/-!
# Kolmogorov–Arnold–Moser theorem (משפט KAM)

The theorem itself is **not** formalised. Checked here:
* `small_divisor`: the first-order correction, with the divisor `m ω₁ − n ω₂`;
* `golden_factor`, `golden_diophantine`: for `x = (√5 − 1)/2` and integers `0 < p ≤ q`, `|q x − p| ≥ 1/(q (x + 2))`, a full proof
  of the Diophantine condition with exponent 1; `golden_const`: the constant is above 0.38;
* `area`: the standard map preserves area; `overlap`: Chirikov's first estimate `K = π²/4`;
* `newton_*`: the quadratic iteration from 10⁻³ and from 10⁻¹.

Observation (axiom): `gap`, the 3:1 Kirkwood gap at 2.50 AU; the bar ± 0.02 AU is **ours**. `kirkwood_within_error_bar`:
Kepler's third law with Jupiter at 5.204 AU puts the resonance inside it (stated for the cubes).

Not checked: the critical value K_c = 0.9716 (a numerical result of Greene), the measure estimate, Arnold diffusion.
-/

namespace WikiPhysics.KAMTheorem

noncomputable section

open Real

theorem small_divisor (ε m n w₁ w₂ C : ℝ) (h : m * w₁ - n * w₂ ≠ 0) :
    w₁ * (-ε / (m * w₁ - n * w₂) * (m * C)) + w₂ * (-ε / (m * w₁ - n * w₂) * (-(n * C))) = -ε * C := by
  have e : w₁ * (-ε / (m * w₁ - n * w₂) * (m * C)) + w₂ * (-ε / (m * w₁ - n * w₂) * (-(n * C)))
      = -ε * C * ((m * w₁ - n * w₂) / (m * w₁ - n * w₂)) := by ring
  rw [e, div_self h, mul_one]

/-- the inverse golden ratio -/
def x : ℝ := (√5 - 1) / 2

lemma s5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

lemma x_root : x ^ 2 + x = 1 := by
  have := s5
  unfold x; nlinarith

lemma s5_bounds : (2.236 : ℝ) < √5 ∧ √5 < (2.2361 : ℝ) := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

lemma x_bounds : (0.618 : ℝ) < x ∧ x < (0.6181 : ℝ) := by
  obtain ⟨a, b⟩ := s5_bounds
  unfold x; constructor <;> linarith

theorem golden_factor (p q : ℝ) : (p - q * x) * (p + q * (x + 1)) = p ^ 2 + p * q - q ^ 2 := by
  have h := x_root
  have : (p - q * x) * (p + q * (x + 1)) = p ^ 2 + p * q - q ^ 2 * (x ^ 2 + x) := by ring
  rw [this, h]; ring

lemma nonzero (p q : ℤ) (hp : 0 < p) (hq : 0 < q) : p ^ 2 + p * q - q ^ 2 ≠ 0 := by
  intro h
  have irr : Irrational (√5) := by
    have := Nat.Prime.irrational_sqrt (show Nat.Prime 5 by norm_num)
    simpa using this
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hR : (p : ℝ) ^ 2 + p * q - (q : ℝ) ^ 2 = 0 := by exact_mod_cast h
  have hy : (0 : ℝ) ≤ (2 * (p : ℝ) + q) / q := by positivity
  have hsq : ((2 * (p : ℝ) + q) / q) ^ 2 = 5 := by
    rw [div_pow, div_eq_iff (by positivity)]
    nlinarith
  have e : √5 = (2 * (p : ℝ) + q) / q := by
    rw [← hsq, Real.sqrt_sq hy]
  apply irr
  refine ⟨(2 * (p : ℚ) + q) / q, ?_⟩
  rw [e]
  push_cast
  ring

theorem golden_diophantine (p q : ℤ) (hp : 0 < p) (hpq : p ≤ q) :
    1 / ((q : ℝ) * (x + 2)) ≤ |(q : ℝ) * x - p| := by
  have hq : 0 < q := lt_of_lt_of_le hp hpq
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hle : (p : ℝ) ≤ q := by exact_mod_cast hpq
  have hx := x_bounds.1
  have n1 : (1 : ℝ) ≤ |(p : ℝ) ^ 2 + p * q - (q : ℝ) ^ 2| := by
    have := Int.one_le_abs (nonzero p q hp hq)
    exact_mod_cast this
  have fpos : (0 : ℝ) < (p : ℝ) + q * (x + 1) := by
    have : (0 : ℝ) < (q : ℝ) * (x + 1) := mul_pos hqR (by linarith)
    linarith
  have fle : (p : ℝ) + q * (x + 1) ≤ q * (x + 2) := by
    have : (q : ℝ) * (x + 2) = q + q * (x + 1) := by ring
    linarith
  have dpos : (0 : ℝ) < (q : ℝ) * (x + 2) := lt_of_lt_of_le fpos fle
  rw [← golden_factor, abs_mul, abs_of_pos fpos, abs_sub_comm] at n1
  rw [div_le_iff₀ dpos]
  calc (1 : ℝ) ≤ |(q : ℝ) * x - p| * ((p : ℝ) + q * (x + 1)) := n1
    _ ≤ |(q : ℝ) * x - p| * ((q : ℝ) * (x + 2)) := mul_le_mul_of_nonneg_left fle (abs_nonneg _)

theorem golden_const : (0.38 : ℝ) < 1 / (x + 2) := by
  obtain ⟨a, b⟩ := x_bounds
  rw [lt_div_iff₀ (by linarith)]; linarith

/-- linearised standard map, `c = K cos θ` -/
theorem area (c : ℝ) : 1 * (1 + c) - c * 1 = 1 := by ring

theorem overlap (K : ℝ) (hK : 0 ≤ K) (h : 4 * √K = 2 * π) : K = π ^ 2 / 4 := by
  have h1 : √K = π / 2 := by linarith
  have h2 : √K ^ 2 = K := Real.sq_sqrt hK
  rw [← h2, h1]; ring

theorem newton_small : (10 * (1e-3) ^ 2 : ℝ) = 1e-5 ∧ (100 * (1e-5) ^ 2 : ℝ) = 1e-8 ∧
    (1000 * (1e-8) ^ 2 : ℝ) = 1e-13 ∧ (10000 * (1e-13) ^ 2 : ℝ) = 1e-22 := by norm_num

theorem newton_large : (10 * (1e-1) ^ 2 : ℝ) = 1e-1 ∧ (100 * (1e-1) ^ 2 : ℝ) = 1 := by norm_num

/-! ## Kirkwood gap -/

axiom gap : ℝ
axiom gap_bar : (pm 2.50 0.02).mem gap

/-- the resonance distance `a` satisfies `a³ = 5.204³/9` -/
theorem kirkwood_within_error_bar (a : ℝ) (ha : 0 < a) (h : a ^ 3 = 5.204 ^ 3 / 9) : (pm 2.50 0.02).mem a := by
  constructor
  · show (2.50 : ℝ) - 0.02 ≤ a
    by_contra hc
    push_neg at hc
    have : a ^ 3 < (2.50 - 0.02 : ℝ) ^ 3 := by gcongr
    rw [h] at this
    norm_num at this
  · show a ≤ (2.50 : ℝ) + 0.02
    by_contra hc
    push_neg at hc
    have : (2.50 + 0.02 : ℝ) ^ 3 < a ^ 3 := by gcongr
    rw [h] at this
    norm_num at this

end

end WikiPhysics.KAMTheorem
