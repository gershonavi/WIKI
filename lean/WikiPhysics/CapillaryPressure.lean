import WikiPhysics.Basic

/-!
# Capillary pressure (לחץ נימי)

**No experimental axiom.** The article's numbers (oil–water transition zone, seal capacity,
centrifuge pressure, microchannel pressures, frost-heave pressure) are evaluations of
standard formulas with typical inputs, not comparisons with a specific published
measurement.

Exact checks of the derivations:
* `tube_force_balance`: `2πrγ cosθ = P_c πr² ⇔ P_c = 2γ cosθ / r`;
* `height_above_fwl`: `P_c = Δρ g h ⇔ h = P_c/(Δρ g)`;
* `rect_channel`: the energy argument for a rectangular channel,
  `−dE/dV` with `dE = −γ[(c_t + c_b) w + (c_l + c_r) d] dx`, `dV = w d dx`;
* `centrifuge`: `∫_{r₁}^{r₂} Δρ ω² r dr = ½ Δρ ω² (r₂² − r₁²)`;
* `leverett_bundle`: for a bundle of equal tubes (`k = φr²/8`, `P_c = 2γ cosθ/r`) the
  Leverett function satisfies `J² = P_c² (k/φ)/(γ cosθ)² = 1/2`;
* `washburn_rate`: with the Poiseuille mean speed driven by `P_c`,
  `d(L²)/dt = 2L·U = rγ cosθ/(2μ)` is constant (Lucas–Washburn);
* numbers: transition zone `30.58 m`, seal column `∈ (1274, 1275)` m, mercury conversion
  factor `485·0.766/30 ∈ (12.38, 12.39)`, Clapeyron frost pressure
  `917·334000/273.15 ∈ (1.121, 1.122) MPa per kelvin`.
-/

namespace WikiPhysics.CapillaryPressure

theorem tube_force_balance (r γ c P : ℝ) (hr : 0 < r) :
    2 * Real.pi * r * γ * c = P * (Real.pi * r ^ 2) ↔ P = 2 * γ * c / r := by
  have hp : 0 < Real.pi := Real.pi_pos
  constructor
  · intro h
    field_simp
    have : Real.pi * r * (P * r - 2 * γ * c) = 0 := by linarith
    rcases mul_eq_zero.mp this with h1 | h1
    · exfalso; have : 0 < Real.pi * r := by positivity
      linarith
    · linarith
  · intro h
    rw [h]; field_simp

theorem height_above_fwl (P dρ g h : ℝ) (hd : dρ * g ≠ 0) : P = dρ * g * h ↔ h = P / (dρ * g) := by
  constructor
  · intro h1; rw [eq_div_iff hd]; linear_combination -h1
  · intro h1; have h2 := (eq_div_iff hd).mp h1; linear_combination -h2

theorem rect_channel (γ ct cb cl cr w d dx : ℝ) (hw : w ≠ 0) (hd : d ≠ 0) (hx : dx ≠ 0) :
    -(-(γ * ((ct + cb) * w + (cl + cr) * d) * dx)) / (w * d * dx)
      = γ * ((ct + cb) / d + (cl + cr) / w) := by
  field_simp
  try ring

theorem centrifuge (dρ ω r1 r2 : ℝ) :
    ∫ r in r1..r2, dρ * ω ^ 2 * r = dρ * ω ^ 2 * ((r2 ^ 2 - r1 ^ 2) / 2) := by
  rw [intervalIntegral.integral_const_mul, integral_id]

theorem leverett_bundle (γ c r φ : ℝ) (hγ : γ ≠ 0) (hc : c ≠ 0) (hr : r ≠ 0) (hφ : φ ≠ 0) :
    (2 * γ * c / r) ^ 2 * ((φ * r ^ 2 / 8) / φ) / (γ * c) ^ 2 = 1 / 2 := by
  field_simp
  ring

theorem washburn_rate (L r γ c μ : ℝ) (hL : L ≠ 0) (hr : r ≠ 0) (hμ : μ ≠ 0) :
    2 * L * (r ^ 2 * (2 * γ * c / r) / (8 * μ * L)) = r * γ * c / (2 * μ) := by
  field_simp
  ring

theorem transition_zone : 2 * (0.03:ℝ) / 1e-6 / (200 * 9.81) < 30.59 ∧
    (30.58:ℝ) < 2 * 0.03 / 1e-6 / (200 * 9.81) := by
  constructor <;> norm_num

theorem seal_column : (1274:ℝ) < 2 * 0.05 / 1e-8 / (800 * 9.81) ∧
    2 * (0.05:ℝ) / 1e-8 / (800 * 9.81) < 1275 := by
  constructor <;> norm_num

theorem mercury_factor : (12.38:ℝ) < 485 * 0.766 / 30 ∧ 485 * (0.766:ℝ) / 30 < 12.39 := by
  constructor <;> norm_num

theorem frost_clapeyron : (1.121e6:ℝ) < 917 * 334000 / 273.15 ∧ 917 * (334000:ℝ) / 273.15 < 1.122e6 := by
  constructor <;> norm_num

end WikiPhysics.CapillaryPressure
