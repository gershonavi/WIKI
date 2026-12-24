import WikiPhysics.Basic

/-!
# Auroral chorus — the electron gyrofrequency where chorus is generated

Chorus is generated near the magnetic equator of a field line, in two bands separated at
half the local electron gyrofrequency f_ce = eB/(2π mₑ). In a dipole field the equatorial
field on the shell L is B₀/L³.

* Constants: e (exact SI), mₑ = 9.1093837015 × 10⁻³¹ kg (CODATA 2018).
* Experimental axiom: Earth's equatorial surface dipole field B₀ (IGRF dipole terms,
  ≈ 29.8 µT), with *our* bar 29.7–29.9 µT.
* Propagation only:
  - `gyro_L4`: at L = 4, f_ce lies between 12.8 and 13.2 kHz (half: 6.4–6.6 kHz);
  - `gyro_L7`: at L = 7, f_ce exceeds 2.4 kHz (half above 1.2 kHz);
  - `range_0p6_1p6_excluded`: so a "gyrofrequency of 0.6–1.6 kHz" cannot describe the
    equator of the L ≤ 7 shells where chorus is usually seen; it fits L ≈ 8–11.
-/

namespace WikiPhysics.AuroralChorus

def meKg : ℝ := 9.1093837015e-31

noncomputable def fce (B L : ℝ) : ℝ := e * B / (2 * Real.pi * meKg * L ^ 3)

def B0bar : Bar := ⟨29.7e-6, 29.9e-6⟩
axiom B0 : ℝ
axiom B0_measured : B0bar.mem B0

theorem gyro_L4 (B : ℝ) (hB : B0bar.mem B) : 12800 < fce B 4 ∧ fce B 4 < 13200 := by
  obtain ⟨h1, h2⟩ := hB
  norm_num [B0bar] at h1 h2
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  unfold fce e meKg
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

theorem gyro_L7 (B : ℝ) (hB : B0bar.mem B) : 2400 < fce B 7 := by
  obtain ⟨h1, h2⟩ := hB
  norm_num [B0bar] at h1 h2
  have p2 := Real.pi_lt_d6
  unfold fce e meKg
  rw [lt_div_iff₀ (by positivity)]
  nlinarith

theorem range_0p6_1p6_excluded (B : ℝ) (hB : B0bar.mem B) : ¬ fce B 7 ≤ 1600 := by
  have := gyro_L7 B hB
  intro h; linarith

end WikiPhysics.AuroralChorus
