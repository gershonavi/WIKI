import WikiPhysics.Basic

/-!
# Acoustic waveguide — the ear canal as a quarter-wave tube

* Experimental axiom: molar gas constant from acoustic resonances in argon (Moldover et al. 1988):
  R = 8.314471 ± 0.000014 J mol⁻¹ K⁻¹.
* Within: for dry air at 20 °C (γ = 1.4, M = 28.9647 g/mol) c² = γRT/M lies in
  [117810.1, 117810.6] m²/s² (c ≈ 343.235 m/s); a tube closed at one end of length
  L = 2.5 cm (an idealised ear canal, end correction neglected) resonates at f = c/(4L), and
  f² = c²/(4L)² lies strictly between 3432² and 3433² Hz², i.e. 3432 Hz < f < 3433 Hz.
  These propagate the bar; γ, T, M and L are taken as given.
* Excluded: Newton's isothermal speed (c² = RT/M ≈ 84 150 m²/s²) — its quarter-wave frequency
  would be 2901 Hz.
* Calculations: impedance of a rigid termination is infinite, so the pressure reflection is +1;
  a matched load (Z = ρc/S) reflects nothing — stated as R = (Z_L − Z_c)/(Z_L + Z_c).
-/

namespace WikiPhysics.AcousticWaveguide

axiom gasConstant : ℝ
axiom moldover1988 : (pm 8.314471 0.000014).mem gasConstant

theorem air_sound_speed_sq (r : ℝ) (hr : (pm 8.314471 0.000014).mem r) :
    117810.1 ≤ 1.4 * r * 293.15 / 0.0289647 ∧ 1.4 * r * 293.15 / 0.0289647 ≤ 117810.6 := by
  unfold pm Bar.mem at hr; obtain ⟨h1, h2⟩ := hr
  constructor
  · rw [le_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_le_iff₀ (by norm_num)]; nlinarith

theorem ear_canal_within_error_bar (r : ℝ) (hr : (pm 8.314471 0.000014).mem r) :
    (3432 : ℝ) ^ 2 < 1.4 * r * 293.15 / 0.0289647 / (4 * 0.025) ^ 2 ∧
      1.4 * r * 293.15 / 0.0289647 / (4 * 0.025) ^ 2 < (3433 : ℝ) ^ 2 := by
  obtain ⟨h1, h2⟩ := air_sound_speed_sq r hr
  have e : (4 * 0.025 : ℝ) ^ 2 = 0.01 := by norm_num
  rw [e]
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith

theorem isothermal_excluded (r : ℝ) (hr : (pm 8.314471 0.000014).mem r) :
    r * 293.15 / 0.0289647 / (4 * 0.025) ^ 2 < (3432 : ℝ) ^ 2 := by
  unfold pm Bar.mem at hr; obtain ⟨_, h2⟩ := hr
  have e : (4 * 0.025 : ℝ) ^ 2 = 0.01 := by norm_num
  rw [e, div_lt_iff₀ (by norm_num), div_lt_iff₀ (by norm_num)]; nlinarith

theorem matched_load (Zc : ℝ) (h : Zc ≠ 0) : (Zc - Zc) / (Zc + Zc) = 0 := by
  simp

end WikiPhysics.AcousticWaveguide
