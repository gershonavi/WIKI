import Mathlib

/-!
# Molecular physics — פיזיקה מולקולרית

* `rotation_scale`: ħ²/(Ma²) = (m/M)·ħ²/(ma²); `vibration_scale`: ħ²·E/(Ma²) = (m/M)·E² for E = ħ²/(ma²).
* `rotational_spacing`: B(J+1)(J+2) − BJ(J+1) = 2B(J+1).
* `morse_spacing`, `morse_top`: level spacing and the largest value ω²/(4x) of ωu − xu².
* `co_bond_within_error_bar`: r² = h/(8π²(B/h)μ) from the 115.271 GHz line agrees with the spectroscopic ground-state bond length
  (axiom: 1.131 ± 0.001 Å, OUR bar) within 0.002 Å. Both come from the same kind of measurement: a consistency check.
* `co_spring`, `hcl_dissociation`, `zero_point`: the remaining numbers.
-/

namespace WikiPhysics.MolecularPhysicsBasics

noncomputable section

theorem rotation_scale (h m M a : ℝ) (hm : m ≠ 0) (hM : M ≠ 0) (ha : a ≠ 0) :
    h ^ 2 / (M * a ^ 2) = m / M * (h ^ 2 / (m * a ^ 2)) := by
  first | (field_simp; done) | (field_simp; ring)

theorem vibration_scale (h m M a : ℝ) (hm : m ≠ 0) (hM : M ≠ 0) (ha : a ≠ 0) :
    h ^ 2 * (h ^ 2 / (m * a ^ 2)) / (M * a ^ 2) = m / M * (h ^ 2 / (m * a ^ 2)) ^ 2 := by
  first | (field_simp; done) | (field_simp; ring)

theorem rotational_spacing (B J : ℝ) : B * ((J + 1) * (J + 2)) - B * (J * (J + 1)) = 2 * B * (J + 1) := by ring

theorem morse_spacing (w x v : ℝ) :
    (w * (v + 1 + 1 / 2) - x * (v + 1 + 1 / 2) ^ 2) - (w * (v + 1 / 2) - x * (v + 1 / 2) ^ 2) = w - 2 * x * (v + 1) := by ring

theorem morse_top (w x u : ℝ) (hx : 0 < x) : w * u - x * u ^ 2 ≤ w ^ 2 / (4 * x) := by
  rw [le_div_iff₀ (by linarith)]
  nlinarith [sq_nonneg (w - 2 * x * u)]

/-- square of the CO bond length in Å² from the lowest rotational line -/
def bondSq : ℝ := 6.62607015e-34 / (8 * Real.pi ^ 2 * (115.271e9 / 2) * (12 * 15.9949 / 27.9949 * 1.66053907e-27)) * 1e20

axiom coBond : ℝ
axiom coBond_bar : |coBond - 1.131| ≤ 0.001

theorem bondSq_bounds : (1.130 : ℝ) ^ 2 < bondSq ∧ bondSq < (1.132 : ℝ) ^ 2 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have q1 : (9.869 : ℝ) < Real.pi ^ 2 := by nlinarith
  have q2 : Real.pi ^ 2 < (9.8697 : ℝ) := by nlinarith
  have q0 : 0 < Real.pi ^ 2 := by positivity
  have hD : 0 < 8 * Real.pi ^ 2 * (115.271e9 / 2) * (12 * 15.9949 / 27.9949 * 1.66053907e-27) := by positivity
  unfold bondSq
  rw [div_mul_eq_mul_div]
  constructor
  · rw [lt_div_iff₀ hD]; linarith
  · rw [div_lt_iff₀ hD]; linarith

theorem co_bond_within_error_bar : |Real.sqrt bondSq - coBond| ≤ 0.002 := by
  have h := abs_le.mp coBond_bar
  obtain ⟨b1, b2⟩ := bondSq_bounds
  have h1 : (1.130 : ℝ) < Real.sqrt bondSq := Real.lt_sqrt_of_sq_lt b1
  have h2 : Real.sqrt bondSq < (1.132 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; exact b2
  rw [abs_le]; constructor <;> linarith [h.1, h.2]

theorem co_spring : (1900 : ℝ) < 1.1385e-26 * 4.0875e14 ^ 2 ∧ (1.1385e-26 : ℝ) * 4.0875e14 ^ 2 < 1905 := by
  constructor <;> norm_num

theorem hcl_dissociation : (42350 : ℝ) < 2991 ^ 2 / (4 * 52.8) ∧ (2991 : ℝ) ^ 2 / (4 * 52.8) < 42360 ∧
    (28 : ℝ) < 2991 / (2 * 52.8) ∧ (2991 : ℝ) / (2 * 52.8) < 28.5 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- D₂ vibrates slower by √2: (0.273/0.193)² ≈ 2 -/
theorem zero_point : (1.99 : ℝ) < (0.273 / 0.193) ^ 2 ∧ ((0.273 : ℝ) / 0.193) ^ 2 < 2.01 := by constructor <;> norm_num

end

end WikiPhysics.MolecularPhysicsBasics
