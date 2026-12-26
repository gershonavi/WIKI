import WikiPhysics.Basic

/-!
# Kibble balance (מאזני קיבל)

Checks of the worked examples of the article.

* **Elimination of `BL`**: from the weighing mode `BL · I = m g` and the velocity mode
  `U = BL · v` follows `U I = m g v` (symbolic, `BL ≠ 0`).
* **Quantum electrical standards**: with Josephson voltages `U = n f h/(2e)` and a quantum Hall
  resistance `R = h/(i e²)`, the electrical power `U₁ (U₂/R)` equals `i n₁ n₂ f₁ f₂ h / 4`
  (symbolic), so `m = i n₁ n₂ f₁ f₂ h/(4 g v)`.
* **Worked numbers**: `m = 1 kg`, `g = 9.81 m/s²`, `v = 2 mm/s`, `BL = 400 T m`: power
  `0.01962 W`, current `24.525 mA`, voltage `0.8 V`; a Josephson array at 70 GHz needs between
  5526 and 5528 junctions for 0.8 V (`K_J = 2e/h` exact).

**Experimental axiom**: the Planck constant measured with the NRC Kibble balance (2017),
`h = 6.626070133(60) × 10⁻³⁴ J s` (value and bar as quoted from memory). The exact SI value
fixed in 2019 lies inside the bar (`exact_h_within_error_bar`). This is a consistency check:
the fixed value was chosen from a weighted average that includes this measurement.
-/

namespace WikiPhysics.KibbleBalance

open WikiPhysics

theorem watt_balance (BL I U m g v : ℝ) (hw : BL * I = m * g) (hv : U = BL * v) :
    U * I = m * g * v := by
  rw [hv, show BL * v * I = (BL * I) * v by ring, hw]

theorem quantum_power (n₁ n₂ f₁ f₂ i hP q : ℝ) (hh : hP ≠ 0) (hq : q ≠ 0) (hi : i ≠ 0) :
    (n₁ * f₁ * hP / (2 * q)) * ((n₂ * f₂ * hP / (2 * q)) / (hP / (i * q ^ 2))) =
      i * n₁ * n₂ * f₁ * f₂ * hP / 4 := by
  first | (field_simp; ring) | field_simp

theorem worked_numbers : (1 : ℝ) * 9.81 * 0.002 = 0.01962 ∧ (1 : ℝ) * 9.81 / 400 = 0.024525 ∧
    (400 : ℝ) * 0.002 = 0.8 ∧ (0.8 : ℝ) * 0.024525 = 0.01962 := by
  norm_num

theorem junction_count : 5526 < 0.8 * (2 * e / h) / 70e9 ∧ 0.8 * (2 * e / h) / 70e9 < 5528 := by
  unfold e h; constructor <;> norm_num

axiom hNRC : ℝ
/-- `6.626070133 × 10⁻³⁴ ± 0.000000060 × 10⁻³⁴` J s. -/
axiom hNRC_bar : (pm 6.626070133e-34 6.0e-42).mem hNRC

theorem exact_h_within_error_bar : (pm 6.626070133e-34 6.0e-42).mem h := by
  unfold pm Bar.mem h; constructor <;> norm_num

end WikiPhysics.KibbleBalance
