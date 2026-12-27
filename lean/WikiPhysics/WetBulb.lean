import WikiPhysics.Basic

/-!
# Wet-bulb thermometer — מדחום רטוב

* `coefficient_within_error_bar`: c_p/(ε L) agrees with the accepted coefficient of ventilated psychrometers,
  (6.62 ± 0.10)·10⁻⁴ per kelvin (**our** bar);
* `balance`: heat in = latent heat out, with h = h_m ρ c_p, gives the psychrometer equation;
* `adiabatic_same`: the adiabatic-saturation energy balance is the same equation when w = ε e/P;
* `example_bracket`: the balance changes sign between 20.0 and 20.2 °C for air at 30 °C and 40 % humidity;
* `inverse_example`: 25/18 °C gives a humidity between 50 and 51 %;
* `skin_loss`: the heat loss of wet skin depends on air temperature and humidity only through the wet-bulb temperature;
* `skin_example`: 80 W/m² for the worked numbers.

Saturation vapour pressures are tabulated values entered as numbers.
**Not checked:** the Lewis relation, the physiological limits, and the reported observations.
-/

namespace WikiPhysics.WetBulb

noncomputable section

def A : ℝ := 1005 / (0.622 * 2.454e6)

axiom A_meas : ℝ
axiom A_bar : 6.52e-4 ≤ A_meas ∧ A_meas ≤ 6.72e-4

theorem coefficient_within_error_bar : 6.52e-4 ≤ A ∧ A ≤ 6.72e-4 ∧ |A - A_meas| < 1.5e-5 := by
  have m := A_bar
  have h1 : 6.58e-4 < A := by unfold A; norm_num
  have h2 : A < 6.59e-4 := by unfold A; norm_num
  refine ⟨by linarith, by linarith, ?_⟩
  rw [abs_lt]; constructor <;> linarith [m.1, m.2]

theorem balance (hm ρ cp L ε P T Tw e es : ℝ) (h1 : hm ≠ 0) (h2 : ρ ≠ 0) (hL : L ≠ 0) (hε : ε ≠ 0) (hP : P ≠ 0)
    (st : hm * ρ * cp * (T - Tw) = L * (hm * ρ * (ε / P) * (es - e))) :
    es - e = cp * P / (ε * L) * (T - Tw) := by
  have k : hm * ρ ≠ 0 := mul_ne_zero h1 h2
  have s : cp * (T - Tw) = L * (ε / P) * (es - e) := by
    apply mul_left_cancel₀ k; linear_combination st
  have t : cp * P / (ε * L) * (T - Tw) = P / (ε * L) * (cp * (T - Tw)) := by ring
  rw [t, s]
  first | (field_simp; ring) | field_simp

theorem adiabatic_same (cp L ε P T Tw e es : ℝ) (hL : L ≠ 0) (hε : ε ≠ 0) (hP : P ≠ 0)
    (en : cp * (T - Tw) = L * (ε * es / P - ε * e / P)) :
    es - e = cp * P / (ε * L) * (T - Tw) := by
  have t : cp * P / (ε * L) * (T - Tw) = P / (ε * L) * (cp * (T - Tw)) := by ring
  rw [t, en]
  first | (field_simp; ring) | field_simp

theorem example_bracket : (2338 : ℝ) < 0.4 * 4243 + 66.7 * (30 - 20) ∧ (0.4 * 4243 + 66.7 * (30 - 20.2) : ℝ) < 2367 := by
  constructor <;> norm_num

theorem inverse_example : (0.50 : ℝ) < (2064 - 66.7 * (25 - 18)) / 3169 ∧ ((2064 - 66.7 * (25 - 18)) / 3169 : ℝ) < 0.51 := by
  constructor <;> norm_num

theorem skin_loss (h g Ts T Tw e esS esW : ℝ) (hg : g ≠ 0) (ps : esW - e = g * (T - Tw)) :
    h * ((Ts - T) + (esS - e) / g) = h * ((Ts - Tw) + (esS - esW) / g) := by
  have e1 : e = esW - g * (T - Tw) := by linarith
  have e2 : (esS - e) / g = (esS - esW) / g + (T - Tw) := by
    rw [e1]; first | (field_simp; ring) | field_simp
  rw [e2]; ring

theorem skin_example : (80 : ℝ) < 5 * ((35 - 32) + (5623 - 4755) / 66.7) ∧
    (5 * ((35 - 32) + (5623 - 4755) / 66.7) : ℝ) < 80.1 := by
  constructor <;> norm_num

end

end WikiPhysics.WetBulb
