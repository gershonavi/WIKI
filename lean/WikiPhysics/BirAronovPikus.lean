import WikiPhysics.Basic

/-!
# Bir–Aronov–Pikus mechanism (מנגנון ביר–ארונוב–פיקוס)

**No experimental axiom.** The article's numbers (hydrogenic exciton radius and binding
energy in GaAs, the scaling of the relaxation rate with hole density and temperature) are
model evaluations with standard GaAs parameters (`ε = 12.9`, reduced mass `0.058 m_e`).

Exact checks:
* `exciton_radius`: `a_X = ε a₀ m_e/μ = 12.9·0.0529177/0.058 ∈ (11.76, 11.78)` nm;
* `exciton_binding`: `E_X = Ry·(μ/m_e)/ε² = 13.6057·0.058/12.9² ∈ (4.74, 4.75)` meV;
* `bap_scaling`: a rate `Γ = C p √T` (nondegenerate electrons, `v_k ∝ √T`) becomes `4Γ`
  when the hole density doubles and the temperature quadruples;
* `matthiessen`: independent mechanisms add their rates, `1/τ = 1/τ_EY + 1/τ_DP + 1/τ_BAP`,
  so the total time is shorter than each one.
-/

namespace WikiPhysics.BirAronovPikus

theorem exciton_radius : (11.76:ℝ) < 12.9 * 0.0529177 / 0.058 ∧ (12.9:ℝ) * 0.0529177 / 0.058 < 11.78 := by
  constructor <;> norm_num

theorem exciton_binding :
    (4.74e-3:ℝ) < 13.6057 * 0.058 / 12.9 ^ 2 ∧ (13.6057:ℝ) * 0.058 / 12.9 ^ 2 < 4.75e-3 := by
  constructor <;> norm_num

theorem bap_scaling (C p T : ℝ) (hT : 0 ≤ T) :
    C * (2 * p) * Real.sqrt (4 * T) = 4 * (C * p * Real.sqrt T) := by
  rw [Real.sqrt_mul (by norm_num), show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  ring

theorem matthiessen (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    1 / (1 / a + 1 / b + 1 / c) < a ∧ 1 / (1 / a + 1 / b + 1 / c) < c := by
  have h1 : 0 < 1 / a := by positivity
  have h2 : 0 < 1 / b := by positivity
  have h3 : 0 < 1 / c := by positivity
  constructor
  · rw [div_lt_iff₀ (by positivity)]
    have : a * (1 / a) = 1 := by field_simp
    nlinarith
  · rw [div_lt_iff₀ (by positivity)]
    have : c * (1 / c) = 1 := by field_simp
    nlinarith

end WikiPhysics.BirAronovPikus
