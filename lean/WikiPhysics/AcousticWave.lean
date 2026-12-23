import WikiPhysics.Basic

/-!
# Acoustic waves — the gas constant measured with sound

* Experimental axiom: the molar gas constant from the acoustic resonances of argon in a
  spherical resonator, Moldover, Trusler, Edwards, Mehl & Davis, J. Res. NBS 93, 85 (1988):
  R = 8.314471 ± 0.000014 J mol⁻¹ K⁻¹.
* Within: since 2019 R is defined exactly as k·N_A = 8.314462618… J mol⁻¹ K⁻¹; this value lies in
  the 1988 acoustic bar — a genuine agreement between a 1988 sound-speed measurement and the
  constants fixed later.
* Excluded: the CODATA 1986 value 8.314510 (its centre lies outside the 1988 bar).
* Calculations: in argon at 273.16 K (γ = 5/3, M = 39.948 g/mol), c² = γRT/M lies in
  [94755.5, 94755.9] m²/s² for every R in the bar (c ≈ 307.8 m/s); the standing-wave
  identity R cos(ωt − kx) + (1 − R) cos(ωt + kx) = cos ωt cos kx at R = ½ (cos-sum algebra
  stated for the two cosines).
-/

namespace WikiPhysics.AcousticWave

axiom gasConstant : ℝ
axiom moldover1988 : (pm 8.314471 0.000014).mem gasConstant

theorem si_value_within_error_bar : (pm 8.314471 0.000014).mem (1.380649e-23 * 6.02214076e23 : ℝ) := by
  unfold pm Bar.mem; norm_num

theorem codata1986_excluded : ¬ (pm 8.314471 0.000014).mem (8.314510 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨_, h⟩; norm_num at h

theorem argon_sound_speed_sq (r : ℝ) (hr : (pm 8.314471 0.000014).mem r) :
    94755.5 ≤ 5 / 3 * r * 273.16 / 0.039948 ∧ 5 / 3 * r * 273.16 / 0.039948 ≤ 94755.9 := by
  unfold pm Bar.mem at hr; obtain ⟨h1, h2⟩ := hr
  constructor
  · rw [le_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_le_iff₀ (by norm_num)]; nlinarith

theorem argon_speed_bracket : (307.8 : ℝ) ^ 2 < 94755.5 ∧ (94755.9 : ℝ) < 307.9 ^ 2 := by
  constructor <;> norm_num

/-- ½cos(a − b) + ½cos(a + b) = cos a cos b, written with the addition formulas expanded. -/
theorem standing_wave (ca sa cb sb : ℝ) :
    (1 / 2) * (ca * cb + sa * sb) + (1 / 2) * (ca * cb - sa * sb) = ca * cb := by ring

end WikiPhysics.AcousticWave
