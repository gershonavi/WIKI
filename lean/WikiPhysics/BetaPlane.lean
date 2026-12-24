import WikiPhysics.Basic

/-!
# Beta plane — the Rossby parameter and Rossby waves on the Earth

β = 2Ω cos φ₀ / a; barotropic Rossby waves on the β-plane: ω = −βk/(k² + l²), so the zonal phase
speed relative to the flow is −β/K² and a wave is stationary in a westerly U when K² = β/U.

* Experimental axiom: the Earth's mean angular velocity, Ω = 7.292115 × 10⁻⁵ rad/s, with *our*
  bar ± 0.000001 × 10⁻⁵ (much wider than the IERS uncertainty). The mean radius a = 6371 km is
  taken as given. Everything below is propagation of Ω, not an independent test.
* `beta_45`: for every Ω in the bar, β at 45° (cos 45° = √2/2) lies between 1.618 × 10⁻¹¹ and
  1.620 × 10⁻¹¹ m⁻¹ s⁻¹.
* `beta_equator`: 2Ω/a lies between 2.289 × 10⁻¹¹ and 2.290 × 10⁻¹¹ m⁻¹ s⁻¹.
* `rossby_speed`: with β = 1.619 × 10⁻¹¹ and a 6000 km wave, β/k² = β(6 × 10⁶/2π)² is between 14.7
  and 14.8 m/s (westward relative to the flow).
* `ocean_long_wave`: the long baroclinic Rossby wave speed βR² with β = 1.98 × 10⁻¹¹ and R = 40 km
  is 3.17 cm/s.
-/

namespace WikiPhysics.BetaPlane

def aE : ℝ := 6.371e6

def barOmega : Bar := ⟨7.292115e-5 - 0.000001e-5, 7.292115e-5 + 0.000001e-5⟩
axiom Omega : ℝ
axiom Omega_measured : barOmega.mem Omega

theorem beta_45 (w : ℝ) (hw : barOmega.mem w) :
    1.618e-11 < 2 * w * (Real.sqrt 2 / 2) / aE ∧ 2 * w * (Real.sqrt 2 / 2) / aE < 1.620e-11 := by
  obtain ⟨h1, h2⟩ := hw
  norm_num [barOmega] at h1 h2
  have s1 : (1.41421 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have s2 : Real.sqrt 2 < (1.41422 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  unfold aE
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith

theorem beta_equator (w : ℝ) (hw : barOmega.mem w) :
    2.289e-11 < 2 * w / aE ∧ 2 * w / aE < 2.290e-11 := by
  obtain ⟨h1, h2⟩ := hw
  norm_num [barOmega] at h1 h2
  unfold aE
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith

theorem rossby_speed : (14.7 : ℝ) < 1.619e-11 * (6e6 / (2 * Real.pi)) ^ 2 ∧
    1.619e-11 * (6e6 / (2 * Real.pi)) ^ 2 < (14.8 : ℝ) := by
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  have hp := Real.pi_pos
  rw [div_pow]
  constructor
  · rw [mul_div_assoc', lt_div_iff₀ (by positivity)]; nlinarith
  · rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith

theorem ocean_long_wave : (1.98e-11 : ℝ) * 40000 ^ 2 = 0.03168 := by norm_num

end WikiPhysics.BetaPlane
