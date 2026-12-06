import WikiPhysics.Basic

/-!
# Sound speed gradient — worked numbers

* c(T) = c₀√(T/T₀): dc/dT = c₀/(2T₀) ≈ 0.606 m/s per kelvin at 0 °C; c(20 °C) ≈ 343.2 m/s;
* standard lapse rate 6.5 K/km → g = dc/dz ≈ −0.0039 s⁻¹ → ray radius R = c/|g| ≈ 86 km;
* shadow-zone distance √(2Rh_s) + √(2Rh_r) for 2 m source and receiver ≈ 1.18 km;
* ocean pressure gradient 0.016 s⁻¹ → R ≈ 94 km;
* Snell invariant cos θ / c: a ray launched at 1° rises until c has grown by the factor 1/cos 1°;
* Laplace's c₀ = √(γRT₀/M) against Wong's measurement (the 20 °C value is excluded at 0 °C).
-/

namespace WikiPhysics.SoundSpeedGradient

/-- Temperature coefficient at 0 °C: 331.3/(2 × 273.15) ∈ (0.606, 0.607) m/s/K. -/
theorem dcdT : (0.606 : ℝ) < 331.3 / (2 * 273.15) ∧ (331.3 : ℝ) / (2 * 273.15) < 0.607 := by
  constructor <;> norm_num

/-- c(20 °C) = 331.3·√(293.15/273.15): with the square of 343.2 bounds, ∈ (343.1, 343.3). -/
theorem c20 : (343.1 : ℝ) < 331.3 * Real.sqrt (293.15 / 273.15) ∧
    331.3 * Real.sqrt (293.15 / 273.15) < (343.3 : ℝ) := by
  have h1 : (1.03565 : ℝ) < Real.sqrt (293.15 / 273.15) :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have h2 : Real.sqrt (293.15 / 273.15) < (1.03597 : ℝ) :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  constructor <;> nlinarith

/-- Standard lapse: g = 0.6065 × 0.0065 ∈ (0.00394, 0.00395) s⁻¹. -/
theorem lapse_gradient : (0.00394 : ℝ) < 0.6065 * 0.0065 ∧ (0.6065 : ℝ) * 0.0065 < 0.00395 := by
  constructor <;> norm_num

/-- Ray radius R = c/|g| = 340.3/0.003942 ∈ (86 300, 86 400) m. -/
theorem ray_radius : (86300 : ℝ) < 340.3 / 0.003942 ∧ (340.3 : ℝ) / 0.003942 < 86400 := by
  constructor <;> norm_num

/-- Shadow zone, source and listener 2 m high: 2√(2·86 330·2) = 2√345 320 ∈ (1175, 1176) m. -/
theorem shadow_distance : (1175 : ℝ) < 2 * Real.sqrt 345320 ∧ 2 * Real.sqrt 345320 < (1176 : ℝ) := by
  have h1 : (587.6 : ℝ) < Real.sqrt 345320 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have h2 : Real.sqrt 345320 < (587.7 : ℝ) := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  constructor <;> linarith

/-- Ocean, pressure term 0.016 s⁻¹: R = 1500/0.016 = 93 750 m. -/
theorem ocean_radius : (1500 : ℝ) / 0.016 = 93750 := by norm_num

/-- Linear profile: the ray turns where c₀/cos θ₀ is reached; for θ₀ = 1° (cos ∈ (0.99984, 0.99985)),
c₀ = 340.3 m/s and g = 0.05 s⁻¹ the rise is c₀(1/cos θ₀ − 1)/g ∈ (1.02, 1.10) m. -/
theorem turning_height (co : ℝ) (h1 : 0.99984 < co) (h2 : co < 0.99985) :
    (1.02 : ℝ) < 340.3 * (1 / co - 1) / 0.05 ∧ 340.3 * (1 / co - 1) / 0.05 < (1.10 : ℝ) := by
  have hc : 0 < co := by linarith
  have e1 : (1.00015 : ℝ) < 1 / co := by rw [lt_div_iff₀ hc]; nlinarith
  have e2 : 1 / co < (1.000161 : ℝ) := by rw [div_lt_iff₀ hc]; nlinarith
  generalize 1 / co = u at e1 e2 ⊢
  have key : 340.3 * (u - 1) / 0.05 = 6806 * (u - 1) := by ring
  rw [key]
  constructor <;> linarith

/-! ## The reference value c₀ -/

/-- Wong (1986): speed of sound in dry air at 0 °C = 331.29 ± 0.04 m/s. -/
axiom c0 : ℝ
axiom c0_measured : (pm 331.29 0.04).mem c0

/-- Laplace: c₀² = γ R T₀ / M with γ = 1.4, T₀ = 273.15 K, M = 0.028965 kg/mol. -/
noncomputable def c0sq : ℝ := 1.4 * R * 273.15 / 0.028965

theorem laplace_within_error_bar : (pm 331.29 0.04).mem (Real.sqrt c0sq) := by
  have hc : (109726.6 : ℝ) < c0sq ∧ c0sq < 109779.5 := by
    unfold c0sq R kB NA; constructor <;> norm_num
  obtain ⟨h1, h2⟩ := hc
  constructor
  · change (331.29 : ℝ) - 0.04 ≤ _
    exact ((Real.lt_sqrt (by norm_num)).mpr (by nlinarith)).le
  · change _ ≤ (331.29 : ℝ) + 0.04
    exact ((Real.sqrt_lt' (by norm_num)).mpr (by nlinarith)).le

/-- Using the 20 °C value (343 m/s) at 0 °C is excluded. -/
theorem c20_at_zero_excluded : ¬ (pm 331.29 0.04).mem 343 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

end WikiPhysics.SoundSpeedGradient
