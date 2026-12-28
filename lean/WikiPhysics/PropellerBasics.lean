import Mathlib

/-!
# Propeller — מדחף

* `half_before`: equal energy and momentum balances force a = b/2 (Froude). `efficiency`: TV over the power is V/(V + a).
* `quadratic`: with a = (V/2)(s − 1), s² = 1 + C, the thrust equation a² + Va = CV²/4 holds; `efficiency_loading`: η = 2/(1 + s).
* `efficiency_le_one`: the limit is below 1 for every positive load. `load_eight`: C = 8 gives one half.
* `coefficients`: η = (J/2π)(K_T/K_Q). `ship`, `ship_half_diameter`, `wright`, `drone`, `slip`, `cavitation`, `advance`: the worked numbers.
No experimental axiom: no measured efficiency with a published error bar was found; the 66 % of the Wright brothers is their own estimate and is
only compared with the upper limit (`wright_below_limit`).
-/

namespace WikiPhysics.PropellerBasics

noncomputable section

/-- mdot·b·(V + b/2) = mdot·b·(V + a) -/
theorem half_before (mdot V a b : ℝ) (hm : mdot ≠ 0) (hb : b ≠ 0)
    (h : 1 / 2 * mdot * ((V + b) ^ 2 - V ^ 2) = mdot * b * (V + a)) : a = b / 2 := by
  have h1 : (mdot * b) * (a - b / 2) = 0 := by linear_combination -h
  have h2 : a - b / 2 = 0 := (mul_eq_zero.mp h1).resolve_left (mul_ne_zero hm hb)
  linarith

theorem efficiency (T V a : ℝ) (hT : T ≠ 0) (hV : V + a ≠ 0) : T * V / (T * (V + a)) = V / (V + a) := by
  exact mul_div_mul_left V (V + a) hT

theorem quadratic (V C s : ℝ) (hs : s ^ 2 = 1 + C) : (V / 2 * (s - 1)) ^ 2 + V * (V / 2 * (s - 1)) = C * V ^ 2 / 4 := by
  linear_combination (V ^ 2 / 4) * hs

theorem efficiency_loading (V s : ℝ) (hV : V ≠ 0) (hs : 0 < s) : V / (V + V / 2 * (s - 1)) = 2 / (1 + s) := by
  have h : V + V / 2 * (s - 1) = V * ((1 + s) / 2) := by ring
  have h1 : (1 + s) ≠ 0 := by positivity
  rw [h]
  first | (field_simp; done) | (field_simp; ring)

def limit (C : ℝ) : ℝ := 2 / (1 + Real.sqrt (1 + C))

theorem efficiency_le_one (C : ℝ) (hC : 0 < C) : limit C < 1 := by
  unfold limit
  have h : 1 < Real.sqrt (1 + C) := by
    apply Real.lt_sqrt_of_sq_lt; linarith
  rw [div_lt_one (by linarith)]
  linarith

theorem load_eight : limit 8 = 1 / 2 := by
  unfold limit
  have h : Real.sqrt (1 + 8) = 3 := by
    rw [show (1 + 8 : ℝ) = 3 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [h]; norm_num

theorem limit_bounds (C lo hi : ℝ) (h0 : 0 < lo) (h1 : lo ^ 2 < 1 + C) (h2 : 1 + C < hi ^ 2) (h3 : 0 < hi) :
    2 / (1 + hi) < limit C ∧ limit C < 2 / (1 + lo) := by
  unfold limit
  have a : lo < Real.sqrt (1 + C) := Real.lt_sqrt_of_sq_lt h1
  have b : Real.sqrt (1 + C) < hi := by rw [Real.sqrt_lt' h3]; exact h2
  constructor
  · exact div_lt_div_of_pos_left (by norm_num) (by linarith) (by linarith)
  · exact div_lt_div_of_pos_left (by norm_num) (by linarith) (by linarith)

/-- loading of the ship: thrust 0.7·80 MW / 13.12 m/s, diameter 9.6 m (area 72.38 m²) -/
def shipLoad : ℝ := 0.7 * 80e6 / 13.12 / (1 / 2 * 1025 * 72.38 * 13.12 ^ 2)

theorem ship : 0.87 < limit shipLoad ∧ limit shipLoad < 0.88 := by
  obtain ⟨a, b⟩ := limit_bounds shipLoad 1.29 1.295 (by norm_num) (by unfold shipLoad; norm_num) (by unfold shipLoad; norm_num) (by norm_num)
  constructor
  · exact lt_trans (by norm_num) a
  · exact lt_trans b (by norm_num)

theorem ship_half_diameter : 0.68 < limit (4 * shipLoad) ∧ limit (4 * shipLoad) < 0.69 := by
  obtain ⟨a, b⟩ := limit_bounds (4 * shipLoad) 1.91 1.92 (by norm_num) (by unfold shipLoad; norm_num) (by unfold shipLoad; norm_num) (by norm_num)
  constructor
  · exact lt_trans (by norm_num) a
  · exact lt_trans b (by norm_num)

def wrightLoad : ℝ := 278 / (1 / 2 * 1.225 * 5.27 * 10.73 ^ 2)

theorem wright : 0.86 < limit wrightLoad ∧ limit wrightLoad < 0.87 := by
  obtain ⟨a, b⟩ := limit_bounds wrightLoad 1.32 1.325 (by norm_num) (by unfold wrightLoad; norm_num) (by unfold wrightLoad; norm_num) (by norm_num)
  constructor
  · exact lt_trans (by norm_num) a
  · exact lt_trans b (by norm_num)

theorem wright_below_limit : 0.66 < limit wrightLoad := lt_trans (by norm_num) wright.1

theorem drone : (5.6 : ℝ) ^ 2 < 9.81 / (2 * 1.225 * 0.1257) ∧ (9.81 : ℝ) / (2 * 1.225 * 0.1257) < 5.65 ^ 2 := by constructor <;> norm_num

/-- η = TV/(2πnQ) with T = K_T ρn²D⁴, Q = K_Q ρn²D⁵, V = JnD -/
theorem coefficients (KT KQ ρ n D J : ℝ) (h1 : KQ ≠ 0) (h2 : ρ ≠ 0) (h3 : n ≠ 0) (h4 : D ≠ 0) :
    KT * ρ * n ^ 2 * D ^ 4 * (J * n * D) / (2 * Real.pi * n * (KQ * ρ * n ^ 2 * D ^ 5)) = J / (2 * Real.pi) * (KT / KQ) := by
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  first | (field_simp; done) | (field_simp; ring)

theorem slip : (0.24 : ℝ) < 1 - 7.5 / (0.33 * 30) ∧ (1 : ℝ) - 7.5 / (0.33 * 30) < 0.25 := by constructor <;> norm_num

theorem cavitation : (41.5 : ℝ) ^ 2 < 2 * 1.79e5 / (0.2 * 1025) ∧ (2 : ℝ) * 1.79e5 / (0.2 * 1025) < 42 ^ 2 := by constructor <;> norm_num

theorem advance : (0.78 : ℝ) < 60 / (40 * 1.9) ∧ (60 : ℝ) / (40 * 1.9) < 0.79 := by constructor <;> norm_num

/-- twice the power gives 26 % more speed when the power grows with the cube of the speed -/
theorem cube_law : (1.259 : ℝ) ^ 3 < 2 ∧ (2 : ℝ) < 1.26 ^ 3 := by constructor <;> norm_num

end

end WikiPhysics.PropellerBasics
