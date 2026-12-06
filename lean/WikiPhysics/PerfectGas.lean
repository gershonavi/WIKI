import WikiPhysics.Basic

/-!
# Perfect gas (גז מושלם)

* (∂U/∂V)_T = T(∂P/∂T)_V − P. Ideal gas P = nRT/V: T·(nR/V) − nRT/V = 0, so U = U(T).
  Van der Waals P = nRT/(V − nb) − an²/V²: the "internal pressure" is an²/V².
* Mayer: C_P − C_V = R per mole; γ = 5/3 (monatomic, C_V = 3R/2), 7/5 (rigid diatomic, C_V = 5R/2).
* Speed of sound in dry air at 0 °C (M = 0.0289647 kg/mol): Laplace √(γRT/M) with γ = 7/5 lies in
  (331.3, 331.33) m/s, inside the measured 331.29 ± 0.04 m/s (Wong 1986); Newton's isothermal √(RT/M) ≈ 280 m/s
  is excluded.
* Calorically perfect compression stage: T₂ = T₁·r^{2/7}; with r = 1.3, T₁ = 288 K: T₂⁷ = 288⁷·1.3², T₂ ∈ (310.4, 310.5) K.
-/

namespace WikiPhysics.PerfectGas

theorem ideal_internal_pressure (n R T V : ℝ) (hV : V ≠ 0) : T * (n * R / V) - n * R * T / V = 0 := by
  field_simp; ring

theorem vdw_internal_pressure (n R T V a b : ℝ) :
    T * (n * R / (V - n * b)) - (n * R * T / (V - n * b) - a * n ^ 2 / V ^ 2) = a * n ^ 2 / V ^ 2 := by ring

theorem mayer (R Cv : ℝ) : (Cv + R) - Cv = R := by ring

theorem gamma_monatomic : ((3 / 2 : ℚ) + 1) / (3 / 2) = 5 / 3 := by norm_num
theorem gamma_diatomic : ((5 / 2 : ℚ) + 1) / (5 / 2) = 7 / 5 := by norm_num

axiom c_air0 : ℝ
axiom c_air0_bar : (pm 331.29 0.04).mem c_air0

theorem laplace_bounds : 331.30 < Real.sqrt (7 / 5 * 8.314462618 * 273.15 / 0.0289647) ∧
    Real.sqrt (7 / 5 * 8.314462618 * 273.15 / 0.0289647) < 331.33 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem laplace_within_error_bar (c : ℝ) (h1 : 331.30 < c) (h2 : c < 331.33) : (pm 331.29 0.04).mem c := by
  constructor
  · show (331.29 : ℝ) - 0.04 ≤ c; linarith
  · show c ≤ (331.29 : ℝ) + 0.04; linarith

theorem newton_excluded (c : ℝ) (h : c ^ 2 = 8.314462618 * 273.15 / 0.0289647) (hc : 0 < c) :
    ¬ (pm 331.29 0.04).mem c := by
  rintro ⟨h1, _⟩
  norm_num at h1
  nlinarith

theorem compressor_stage (T : ℝ) (hT : 0 < T) (h : T ^ 7 = 288 ^ 7 * 1.3 ^ 2) : 310.4 < T ∧ T < 310.5 := by
  constructor
  · by_contra hn; push_neg at hn
    have := pow_le_pow_left₀ hT.le hn 7
    rw [h] at this; norm_num at this
  · by_contra hn; push_neg at hn
    have := pow_le_pow_left₀ (by norm_num) hn 7
    rw [h] at this; norm_num at this

end WikiPhysics.PerfectGas
