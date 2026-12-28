import WikiPhysics.Basic

/-!
# Heat transfer coefficient (מקדם מעבר חום)

Exact statements:
* `film`: `k ΔT/δ = h ΔT` for `h = k/δ`; `radiation_factor`: the factorisation behind `h_r = 4εσT³`, with the exact limit value;
* `series`: equal flux through three resistances gives `ΔT = q (R₁ + R₂ + R₃)`;
* `critical_radius`: the derivative of `log r/(k) + 1/(r h)` vanishes at `r = k/h`, and the value there is a minimum;
* `log_mean`: the integrated heat-exchanger relation gives the logarithmic mean;
* `cooling`: the exponential solves the lumped equation;
* the worked numbers of the window, the exchanger, the sphere and the wire.

No experimental axiom: `h` is fitted to experiments case by case, and the article quotes only typical ranges and rounded design values
(surface resistances 0.13 and 0.04 of building standards, material properties: handbook values, from memory).
-/

namespace WikiPhysics.HeatTransferCoefficient

noncomputable section

open Real

theorem film (k d dT : ℝ) : k * dT / d = (k / d) * dT := by ring

theorem radiation_factor (a b : ℝ) : a ^ 4 - b ^ 4 = (a - b) * ((a + b) * (a ^ 2 + b ^ 2)) := by ring

theorem radiation_limit (T : ℝ) : (T + T) * (T ^ 2 + T ^ 2) = 4 * T ^ 3 := by ring

theorem radiation_example : (5.1 : ℝ) < 4 * 0.9 * 5.670374e-8 * 293 ^ 3 ∧ (4 : ℝ) * 0.9 * 5.670374e-8 * 293 ^ 3 < 5.2 := by
  constructor <;> norm_num

theorem series (T₀ T₁ T₂ T₃ q R₁ R₂ R₃ : ℝ) (h1 : T₀ - T₁ = q * R₁) (h2 : T₁ - T₂ = q * R₂) (h3 : T₂ - T₃ = q * R₃) :
    T₀ - T₃ = q * (R₁ + R₂ + R₃) := by linear_combination h1 + h2 + h3

theorem window : (5.7 : ℝ) < 1 / (0.13 + 0.004 + 0.04) ∧ (1 : ℝ) / (0.13 + 0.004 + 0.04) < 5.8 ∧
    (114 : ℝ) < 20 / 0.174 ∧ (20 : ℝ) / 0.174 < 115 ∧ (5 : ℝ) < 20 - 20 / 0.174 * 0.13 ∧ (20 : ℝ) - 20 / 0.174 * 0.13 < 5.1 ∧
    (2.8 : ℝ) < 1 / 0.348 ∧ (1 : ℝ) / 0.348 < 2.9 ∧ (12.5 : ℝ) < 20 - 20 / 0.348 * 0.13 ∧ (20 : ℝ) - 20 / 0.348 * 0.13 < 12.6 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem exchanger : (1 : ℝ) / (1 / 5000 + 0.002 / 15 + 1 / 5000) = 1875 ∧
    (49 : ℝ) < 1 / (1 / 50 + 0.002 / 15 + 1 / 5000) ∧ (1 : ℝ) / (1 / 50 + 0.002 / 15 + 1 / 5000) < 50 ∧
    (1071 : ℝ) < 1 / (1 / 5000 + 0.002 / 15 + 1 / 5000 + 0.0004) ∧ (1 : ℝ) / (1 / 5000 + 0.002 / 15 + 1 / 5000 + 0.0004) < 1072 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- `x` is the running temperature difference; along the exchanger `dx/dA = s U x` with `s = (Δ₂ - Δ₁)/Q` -/
theorem log_mean (d₁ d₂ Q U A : ℝ) (h1 : 0 < d₁) (h2 : 0 < d₂) (hne : d₁ ≠ d₂) (hQ : Q ≠ 0)
    (h : log (d₂ / d₁) = (d₂ - d₁) / Q * (U * A)) : Q = U * A * ((d₁ - d₂) / log (d₁ / d₂)) := by
  have e : log (d₁ / d₂) = -log (d₂ / d₁) := by
    rw [← log_inv, inv_div]
  have hl : log (d₁ / d₂) ≠ 0 := by
    rw [log_div h1.ne' h2.ne']
    intro h0
    exact hne (log_injOn_pos h1 h2 (by linarith))
  have h' : log (d₁ / d₂) * Q = (d₁ - d₂) * (U * A) := by
    rw [e, h]; field_simp; ring
  rw [mul_div_assoc', eq_div_iff hl]
  linear_combination h'

theorem exchanger_area : (62790 : ℝ) = 0.5 * 4186 * 30 ∧ (0.74 : ℝ) < 62790 / (1875 * 44.8) ∧ (62790 : ℝ) / (1875 * 44.8) < 0.75 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

theorem cooling (T₀ r t : ℝ) : HasDerivAt (fun t => T₀ * exp (-r * t)) (-r * (T₀ * exp (-r * t))) t := by
  have h0 : HasDerivAt (fun t : ℝ => -r * t) (-r) t := by
    simpa using (hasDerivAt_id t).const_mul (-r)
  convert h0.exp.const_mul T₀ using 1; ring

theorem sphere : (2700 : ℝ) * 900 * 0.01 / (3 * 15) = 540 ∧ (2700 : ℝ) * 900 * 0.01 / (3 * 1000) = 8.1 ∧
    (1000 : ℝ) * 0.00334 / 237 < 0.1 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- the resistance (times 2π) has zero derivative at `r = k/h` -/
theorem critical_radius (k h : ℝ) (hk : 0 < k) (hh : 0 < h) :
    HasDerivAt (fun r => log r / k + (1 / h) * r⁻¹) 0 (k / h) := by
  have hr : k / h ≠ 0 := (div_pos hk hh).ne'
  have h1 := (hasDerivAt_log hr).div_const k
  have h2 := (hasDerivAt_inv hr).const_mul (1 / h)
  convert h1.add h2 using 1
  field_simp
  try ring

/-- and it is a minimum: `log x ≥ 1 - 1/x` with `x = r h/k` -/
theorem critical_is_minimum (k h r : ℝ) (hk : 0 < k) (hh : 0 < h) (hr : 0 < r) :
    log (k / h) / k + (1 / h) * (k / h)⁻¹ ≤ log r / k + (1 / h) * r⁻¹ := by
  have hx : 0 < r / (k / h) := div_pos hr (div_pos hk hh)
  have l := one_sub_inv_le_log_of_pos hx
  rw [log_div hr.ne' (div_pos hk hh).ne'] at l
  have e : (r / (k / h))⁻¹ = k * ((1 / h) * r⁻¹) := by field_simp
  have e2 : (1 / h) * (k / h)⁻¹ = 1 / k := by field_simp
  rw [e] at l
  rw [e2]
  have : (log r - log (k / h)) / k ≥ (1 - k * ((1 / h) * r⁻¹)) / k := by
    exact div_le_div_of_nonneg_right l hk.le
  have e3 : (1 - k * ((1 / h) * r⁻¹)) / k = 1 / k - (1 / h) * r⁻¹ := by
    rw [sub_div, mul_div_cancel_left₀ _ hk.ne']
  have e4 : (log r - log (k / h)) / k = log r / k - log (k / h) / k := sub_div _ _ _
  linarith

theorem wire : (15.9 : ℝ) < 1 / (2 * 3.1416 * 0.001 * 10) ∧ (0.79 : ℝ) < 1 / (2 * 3.1416 * 0.02 * 10) ∧
    (1 : ℝ) / (2 * 3.1416 * 0.02 * 10) < 0.80 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

end

end WikiPhysics.HeatTransferCoefficient
