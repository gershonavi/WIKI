import WikiPhysics.Basic

/-!
# תהודה אקוסטית (Acoustic resonance)

Strings, pipes, rooms and Helmholtz resonators: the resonance conditions and the numbers
quoted in the article.
-/

namespace WikiPhysics.AcousticResonance
open WikiPhysics

/-- Sympathetic strings: the 3rd harmonic of A (440 Hz) and the 4th of E (330 Hz) coincide. -/
theorem sympathetic_1320 : (3 : ℝ) * 440 = 1320 ∧ (4 : ℝ) * 330 = 1320 := by
  constructor <;> norm_num

/-- A closed pipe of length `L` has the same fundamental as an open pipe of length `2L`. -/
theorem closed_equals_open_double (v L : ℝ) : v / (4 * L) = v / (2 * (2 * L)) := by ring

/-- Overblowing a closed pipe gives the 3rd harmonic: a twelfth = an octave (×2) and a
fifth (×3/2) above the fundamental. -/
theorem twelfth : (3 : ℝ) = 2 * (3 / 2) := by norm_num

/-- Lowest axial mode of a 5 m room: `v / (2 L) = 34.3` Hz for v = 343 m/s. -/
theorem room_axial : (343 : ℝ) / (2 * 5) = 34.3 := by norm_num

/-- Driven damped oscillator at resonance: amplitude `F / (m ω₀ γ)` equals `Q` times the static
displacement `F / (m ω₀²)`, with `Q = ω₀ / γ`. -/
theorem resonance_gain (F m ω₀ γ : ℝ) (hm : m ≠ 0) (hω : ω₀ ≠ 0) (hγ : γ ≠ 0) :
    F / (m * ω₀ * γ) = (ω₀ / γ) * (F / (m * ω₀ ^ 2)) := by
  rw [eq_comm, div_mul_div_comm,
    div_eq_div_iff (mul_ne_zero hγ (mul_ne_zero hm (pow_ne_zero 2 hω)))
      (mul_ne_zero (mul_ne_zero hm hω) hγ)]
  ring

/-- Helmholtz resonator, spherical cavity with a hole in the wall (flanged, `L_eq = 0.85 d`), dry
air at 20 °C (v = 343.2 m/s): `f = C √(d / D³)` with `C = (v/π) √(3/6.8)` between 72.5 and 72.6. -/
theorem helmholtz_sphere_constant :
    72.5 < 343.2 / Real.pi * Real.sqrt (3 / 6.8) ∧ 343.2 / Real.pi * Real.sqrt (3 / 6.8) < 72.6 := by
  have hp1 := Real.pi_gt_d4
  have hp2 := Real.pi_lt_d4
  have hs1 : (0.6642 : ℝ) < Real.sqrt (3 / 6.8) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs2 : Real.sqrt (3 / 6.8) < (0.6643 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [div_mul_eq_mul_div]
  constructor
  · rw [lt_div_iff₀ hpi]; nlinarith
  · rw [div_lt_iff₀ hpi]; nlinarith

/-- Derivation of the sphere formula from `f = (v/2π) √(A/(V₀ L))` with `A = π d²/4`,
`V₀ = π D³/6`: the ratio `A / V₀ = 3 d² / (2 D³)`. -/
theorem sphere_area_volume (d D : ℝ) (hD : D ≠ 0) :
    (Real.pi * d ^ 2 / 4) / (Real.pi * D ^ 3 / 6) = 3 * d ^ 2 / (2 * D ^ 3) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [div_eq_div_iff (div_ne_zero (mul_ne_zero hpi (pow_ne_zero 3 hD)) (by norm_num))
    (mul_ne_zero two_ne_zero (pow_ne_zero 3 hD))]
  ring

end WikiPhysics.AcousticResonance
