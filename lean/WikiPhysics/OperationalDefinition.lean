import WikiPhysics.Basic

/-!
# Operational definition — הגדרה אופרציונלית

* No experimental axiom: definitions and worked numbers. The platinum coefficients are the standard ones, taken as given.
* `train`: L/2/(c−v) − L/2/(c+v) = Lv/(c²−v²). `slow_train`, `fast_train`: 10⁻¹³ s and 0.94 μs.
* `platinum`: the linear platinum scale reads 50.37 at 50 °C. `distances`: (1+z)² for z = 0.01 and 1.
* `brinell_formula`: F/(πDh) with h = (D − s)/2 is 2F/(πD(D − s)). `brinell`: 229 (s² = 84).
* `unemployment`: two definitions, two rates. Not proved: d_L = (1+z)² d_A.
* `kappa_balanced`, `kappa_skewed`: Cohen's kappa for the same 80 % agreement with two different base rates. `piston`: pressure under a 10 kg load on 1 cm².
-/

namespace WikiPhysics.OperationalDefinition

noncomputable section

theorem train (L v u : ℝ) (h1 : u - v ≠ 0) (h2 : u + v ≠ 0) :
    L / 2 / (u - v) - L / 2 / (u + v) = L * v / (u ^ 2 - v ^ 2) := by
  have h3 : u ^ 2 - v ^ 2 = (u - v) * (u + v) := by ring
  rw [h3, div_sub_div _ _ h1 h2]
  congr 1
  ring

theorem slow_train : (1e-13 : ℝ) < 300 * 30 / (c ^ 2 - 30 ^ 2) ∧ 300 * 30 / (c ^ 2 - 30 ^ 2) < (1.01e-13 : ℝ) := by
  unfold c; constructor <;> norm_num

theorem fast_train : (0.93e-6 : ℝ) < 300 * (0.6 * c) / (c ^ 2 - (0.6 * c) ^ 2) ∧
    300 * (0.6 * c) / (c ^ 2 - (0.6 * c) ^ 2) < (0.95e-6 : ℝ) := by
  unfold c; constructor <;> norm_num

theorem platinum : (50.37 : ℝ) < 100 * ((50 * 3.908e-3 - 2500 * 5.775e-7) / (100 * 3.908e-3 - 1e4 * 5.775e-7)) ∧
    100 * ((50 * 3.908e-3 - 2500 * 5.775e-7) / (100 * 3.908e-3 - 1e4 * 5.775e-7)) < (50.38 : ℝ) := by
  constructor <;> norm_num

theorem distances : (1 + 1 : ℝ) ^ 2 = 4 ∧ |((1 + 0.01 : ℝ) ^ 2 - 1) - 0.02| < 0.001 := by
  constructor
  · norm_num
  · rw [abs_lt]; constructor <;> norm_num

theorem brinell_formula (F D s : ℝ) (hD : D ≠ 0) (hs : D - s ≠ 0) :
    F / (Real.pi * D * ((D - s) / 2)) = 2 * F / (Real.pi * D * (D - s)) := by
  have hp := Real.pi_ne_zero
  field_simp

theorem root84 : (9.165 : ℝ) ^ 2 < 84 ∧ (84 : ℝ) < 9.1652 ^ 2 := by constructor <;> norm_num

theorem brinell : (228 : ℝ) < 6000 / (3.14159 * 10 * (10 - 9.1651)) ∧
    6000 / (3.14159 * 10 * (10 - 9.1651)) < (229 : ℝ) := by constructor <;> norm_num

theorem unemployment : (0.047 : ℝ) < 0.25 / 5.25 ∧ 0.25 / 5.25 < (0.048 : ℝ) ∧ (0.074 : ℝ) < 0.4 / 5.4 ∧
    0.4 / 5.4 < (0.0745 : ℝ) := by refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

theorem kappa_balanced : ((0.8 - (0.5 * 0.5 + 0.5 * 0.5)) / (1 - (0.5 * 0.5 + 0.5 * 0.5)) : ℚ) = 0.6 := by norm_num

theorem kappa_skewed : |((0.8 - (0.9 * 0.9 + 0.1 * 0.1)) / (1 - (0.9 * 0.9 + 0.1 * 0.1)) : ℝ) - (-0.11)| < 0.002 := by
  rw [abs_lt]; constructor <;> norm_num

theorem piston : (10 * 9.81 / 1e-4 : ℝ) = 981000 := by norm_num

end

end WikiPhysics.OperationalDefinition
