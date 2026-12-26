import WikiPhysics.Basic

/-!
# Acoustic impedance (עכבה אקוסטית)

Checks of the worked examples of the article (`Z = p/U`, `U` the volume velocity).

* **Area step** in a duct, `Z = ρc/S`: going from area `S` to `4S` the pressure reflection
  coefficient `(Z₂ − Z₁)/(Z₂ + Z₁)` is `−0.6`, and the transmitted power fraction
  `1 − R²` is `0.64` (also equal to `4 Z₁ Z₂/(Z₁ + Z₂)²`).
* **Lumped Helmholtz resonator**: with acoustic mass `M = ρ l/S` and compliance
  `C = V/(ρ c²)`, `1/(MC) = c² S/(l V)` (symbolic), so `ω₀ = c √(S/(lV))`, independent of `ρ`.
* **Wine bottle**: `V = 0.75 L`, neck radius 0.9 cm, effective length 9.53 cm, `c = 343.2 m/s`:
  `f₀` between 102 and 104 Hz.
* **Closed–open pipe** of 25 cm: `c/(4L)` = 343.2 Hz.

**Experimental axiom**: the speed of sound in dry air at 20 °C, `343.2 m/s`, with a bar of
`± 0.3 m/s` that is *ours* (value quoted from memory). The ideal-gas prediction
`√(γ R T / M)` with `γ = 1.4`, `T = 293.15 K`, `M = 0.0289647 kg/mol` (our inputs) is
about 343.23 m/s; we prove it lies inside the bar (`sound_speed_within_error_bar`).
-/

namespace WikiPhysics.AcousticImpedance

open WikiPhysics Real

theorem area_step_reflection (Z : ℝ) (hZ : Z ≠ 0) : (Z / 4 - Z) / (Z / 4 + Z) = -0.6 := by
  have h : Z / 4 + Z ≠ 0 := by intro h; apply hZ; linarith
  rw [show Z / 4 - Z = (-3 / 5) * (Z / 4 + Z) by ring, mul_div_assoc, div_self h, mul_one]
  norm_num

theorem area_step_power : 1 - (-0.6 : ℝ) ^ 2 = 0.64 ∧ 4 * 1 * (1 / 4) / (1 + 1 / 4 : ℝ) ^ 2 = 0.64 := by
  constructor <;> norm_num

theorem helmholtz_lumped (ρ c l S V : ℝ) (hρ : ρ ≠ 0) (hc : c ≠ 0) (hl : l ≠ 0) (hS : S ≠ 0) (hV : V ≠ 0) :
    1 / ((ρ * l / S) * (V / (ρ * c ^ 2))) = c ^ 2 * S / (l * V) := by
  first | (field_simp; ring) | field_simp

/-- Bottle: `f₀ = c/(2π) √(S/(l V))` with `S = π r²`. -/
noncomputable def bottle : ℝ := 343.2 / (2 * π) * Real.sqrt (π * 0.009 ^ 2 / (0.0953 * 7.5e-4))

theorem bottle_bounds : 102 < bottle ∧ bottle < 104 := by
  have p1 := pi_gt_d4; have p2 := pi_lt_d4
  have hp : 0 < π := pi_pos
  have hs1 : Real.sqrt (3.1415 * 0.009 ^ 2 / (0.0953 * 7.5e-4)) ≤ Real.sqrt (π * 0.009 ^ 2 / (0.0953 * 7.5e-4)) :=
    Real.sqrt_le_sqrt (by have := p1.le; gcongr)
  have hs2 : Real.sqrt (π * 0.009 ^ 2 / (0.0953 * 7.5e-4)) ≤ Real.sqrt (3.1416 * 0.009 ^ 2 / (0.0953 * 7.5e-4)) :=
    Real.sqrt_le_sqrt (by have := p2.le; gcongr)
  have a1 : (1.886 : ℝ) < Real.sqrt (3.1415 * 0.009 ^ 2 / (0.0953 * 7.5e-4)) := by
    rw [show (1.886 : ℝ) = Real.sqrt (1.886 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have a2 : Real.sqrt (3.1416 * 0.009 ^ 2 / (0.0953 * 7.5e-4)) < 1.888 := by
    rw [show (1.888 : ℝ) = Real.sqrt (1.888 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  unfold bottle
  rw [div_mul_eq_mul_div]
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

theorem closed_open_pipe : (343.2 : ℝ) / (4 * 0.25) = 343.2 := by norm_num

/-! ## Speed of sound in air -/

noncomputable def cIdeal : ℝ := Real.sqrt (1.4 * R * 293.15 / 0.0289647)

axiom cAir : ℝ
/-- `343.2 ± 0.3 m/s` (our bar). -/
axiom cAir_bar : (pm 343.2 0.3).mem cAir

theorem sound_speed_within_error_bar : (pm 343.2 0.3).mem cIdeal := by
  unfold cIdeal pm Bar.mem R kB NA
  constructor
  · rw [show (343.2 - 0.3 : ℝ) = Real.sqrt ((343.2 - 0.3) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  · rw [show (343.2 + 0.3 : ℝ) = Real.sqrt ((343.2 + 0.3) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)

end WikiPhysics.AcousticImpedance
