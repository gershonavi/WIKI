import WikiPhysics.Basic

/-!
# פיזיקה אטמוספירית (Atmospheric physics)

Wien's displacement law: λ_max = b / T, b = 2.897771955 × 10⁻³ m K.
-/

namespace WikiPhysics.Atmosphere

/-- Wien's displacement constant (derived from the exact SI constants), m K. -/
def b : ℝ := 2.897771955e-3

/-- Mean surface temperature of the Earth, K (axiom with error bar 288 ± 2 K). -/
axiom T_earth : ℝ
axiom T_earth_bar : 286 ≤ T_earth ∧ T_earth ≤ 290

/-- Theory predicts the peak of terrestrial emission near 10 μm: between 9.9 and 10.2 μm. -/
theorem earth_peak_near_10um : 9.9e-6 < b / T_earth ∧ b / T_earth < 10.2e-6 := by
  obtain ⟨h1, h2⟩ := T_earth_bar
  have hT : 0 < T_earth := by linarith
  unfold b
  constructor
  · rw [lt_div_iff₀ hT]; nlinarith
  · rw [div_lt_iff₀ hT]; nlinarith

/-- The Sun (photosphere ≈ 5772 K) peaks near 0.50 μm, in visible light. -/
theorem sun_peak_visible : 0.4e-6 < b / 5772 ∧ b / 5772 < 0.7e-6 := by
  unfold b; constructor <;> norm_num

/-- Lunar day ≈ 24 h 50 min: the Moon advances 360°/27.32 d per day against the Earth's
360°/day rotation, so 24 h / (1 − 1/29.53) (synodic month) ≈ 24.84 h. -/
theorem lunar_day : 24.8 < (24 : ℝ) / (1 - 1 / 29.53) ∧ (24 : ℝ) / (1 - 1 / 29.53) < 24.9 := by
  constructor <;> norm_num

end WikiPhysics.Atmosphere
