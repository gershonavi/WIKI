import WikiPhysics.Basic

/-!
# Orbital mechanics (מכניקה מסלולית)

Units: km, s; μ⊕ = 398 600.4418 km³/s², μ☉ = 1.32712440018·10¹¹ km³/s².
* ISS-like circular orbit r = 6798 km: v = √(μ/r) ∈ (7.657, 7.658) km/s.
* Geostationary radius from the sidereal day: a³·4π² = μ T², a ∈ (42 164, 42 164.4) km.
* Vis-viva at periapsis follows from energy + angular momentum (algebraic identity).
* Hohmann LEO (6678 km) → GEO (42 164 km): Δv = (v_p − v₁) + (v₂ − v_a) ∈ (3.891, 3.895) km/s.
* Oberth effect: from a circular orbit of speed v₁, leaving with excess speed v∞ costs √(2v₁² + v∞²) − v₁, which
  is less than v∞ whenever v∞ > v₁/2.
* Rendezvous paradox: a 1 m/s prograde push on the ISS orbit makes it fall behind 3·2π a δv/v ∈ (16.7, 16.8) km
  per orbit.
* Escape from the Solar System at 1 AU: √(2μ☉/AU) ∈ (42.1, 42.2) km/s; from Earth's surface √(2μ/R) ∈ (11.17, 11.19).
* Earth → Mars Hohmann: half-period √(a³)/2 years with a = (1 + 1.5237)/2: between 0.708 and 0.709 yr.
* Mercury: general relativity adds 3888000·μ☉·N/(c² a (1 − e²)) arcsec per century (N = orbits per century),
  inside the observed 42.98 ± 0.04″; Newtonian 0″ and Nordström's −1/6 of it are excluded.
-/

namespace WikiPhysics.OrbitalMechanics

theorem iss_speed : 7.657 < Real.sqrt (398600.4418 / 6798) ∧ Real.sqrt (398600.4418 / 6798) < 7.658 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem geo_radius (a : ℝ) (ha : 0 < a) (h : a ^ 3 * (4 * Real.pi ^ 2) = 398600.4418 * 86164.0905 ^ 2) :
    42164 < a ∧ a < 42164.4 := by
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  have hp2a : (3.141592 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith
  have hp2b : Real.pi ^ 2 < (3.141593 : ℝ) ^ 2 := by nlinarith
  constructor
  · by_contra hn; push_neg at hn
    have h3 : a ^ 3 ≤ 42164 ^ 3 := pow_le_pow_left₀ ha.le hn 3
    have h4 : a ^ 3 * (4 * Real.pi ^ 2) ≤ 42164 ^ 3 * (4 * Real.pi ^ 2) :=
      mul_le_mul_of_nonneg_right h3 (by positivity)
    have h5 : (42164 : ℝ) ^ 3 * (4 * Real.pi ^ 2) < 42164 ^ 3 * (4 * 3.141593 ^ 2) := by nlinarith
    have h6 : (42164 : ℝ) ^ 3 * (4 * 3.141593 ^ 2) < 398600.4418 * 86164.0905 ^ 2 := by norm_num
    linarith
  · by_contra hn; push_neg at hn
    have h3 : (42164.4 : ℝ) ^ 3 ≤ a ^ 3 := pow_le_pow_left₀ (by norm_num) hn 3
    have h4 : (42164.4 : ℝ) ^ 3 * (4 * Real.pi ^ 2) ≤ a ^ 3 * (4 * Real.pi ^ 2) :=
      mul_le_mul_of_nonneg_right h3 (by positivity)
    have h5 : (42164.4 : ℝ) ^ 3 * (4 * 3.141592 ^ 2) < 42164.4 ^ 3 * (4 * Real.pi ^ 2) := by nlinarith
    have h6 : 398600.4418 * 86164.0905 ^ 2 < (42164.4 : ℝ) ^ 3 * (4 * 3.141592 ^ 2) := by norm_num
    linarith

/-- Vis-viva at periapsis: if v_p² = 2μ r_a / (r_p (r_p + r_a)) then v_p²/2 − μ/r_p = −μ/(r_p + r_a) = −μ/2a. -/
theorem vis_viva_periapsis (μ rp ra : ℝ) (hp : 0 < rp) (ha : 0 < ra) :
    (2 * μ * ra / (rp * (rp + ra))) / 2 - μ / rp = -μ / (rp + ra) := by
  have h1 : rp ≠ 0 := hp.ne'
  have h2 : rp + ra ≠ 0 := by linarith
  field_simp; ring

theorem hohmann_leo_geo :
    3.891 < (Real.sqrt (398600.4418 * (2 / 6678 - 1 / 24421)) - Real.sqrt (398600.4418 / 6678)) +
      (Real.sqrt (398600.4418 / 42164) - Real.sqrt (398600.4418 * (2 / 42164 - 1 / 24421))) ∧
    (Real.sqrt (398600.4418 * (2 / 6678 - 1 / 24421)) - Real.sqrt (398600.4418 / 6678)) +
      (Real.sqrt (398600.4418 / 42164) - Real.sqrt (398600.4418 * (2 / 42164 - 1 / 24421))) < 3.895 := by
  have a1 : 7.725 < Real.sqrt (398600.4418 / 6678) := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have a2 : Real.sqrt (398600.4418 / 6678) < 7.726 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have b1 : 10.151 < Real.sqrt (398600.4418 * (2 / 6678 - 1 / 24421)) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have b2 : Real.sqrt (398600.4418 * (2 / 6678 - 1 / 24421)) < 10.152 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have c1 : 1.607 < Real.sqrt (398600.4418 * (2 / 42164 - 1 / 24421)) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have c2 : Real.sqrt (398600.4418 * (2 / 42164 - 1 / 24421)) < 1.608 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have d1 : 3.074 < Real.sqrt (398600.4418 / 42164) := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have d2 : Real.sqrt (398600.4418 / 42164) < 3.075 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> linarith

theorem oberth (v1 vinf : ℝ) (h1 : 0 < v1) (h : v1 < 2 * vinf) :
    Real.sqrt (2 * v1 ^ 2 + vinf ^ 2) - v1 < vinf := by
  have hv : 0 < vinf := by linarith
  have : Real.sqrt (2 * v1 ^ 2 + vinf ^ 2) < vinf + v1 := by
    rw [Real.sqrt_lt' (by linarith)]; nlinarith
  linarith

theorem rendezvous_drift (v : ℝ) (h1 : 7.657 < v) (h2 : v < 7.658) :
    16.7 < 3 * Real.pi * (2 * 6798 * 0.001) / v ∧ 3 * Real.pi * (2 * 6798 * 0.001) / v < 16.8 := by
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  have hv : 0 < v := by linarith
  constructor
  · rw [lt_div_iff₀ hv]; nlinarith
  · rw [div_lt_iff₀ hv]; nlinarith

theorem solar_escape : 42.1 < Real.sqrt (2 * 1.32712440018e11 / 1.495978707e8) ∧
    Real.sqrt (2 * 1.32712440018e11 / 1.495978707e8) < 42.2 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem earth_escape : 11.17 < Real.sqrt (2 * 398600.4418 / 6378.137) ∧
    Real.sqrt (2 * 398600.4418 / 6378.137) < 11.19 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem mars_transfer : 0.708 < Real.sqrt (((1 + 1.5237) / 2) ^ 3) / 2 ∧
    Real.sqrt (((1 + 1.5237) / 2) ^ 3) / 2 < 0.709 := by
  have h1 : 1.416 < Real.sqrt (((1 + 1.5237) / 2) ^ 3) := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : Real.sqrt (((1 + 1.5237) / 2) ^ 3) < 1.418 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> linarith

noncomputable def mercuryGR : ℝ :=
  3888000 * 1.32712440018e20 * (36525 / 87.969) / (299792458 ^ 2 * 5.7909050e10 * (1 - 0.205630 ^ 2))

axiom mercury_obs : ℝ
axiom mercury_obs_bar : (pm 42.98 0.04).mem mercury_obs

theorem mercury_within_error_bar : (pm 42.98 0.04).mem mercuryGR := by
  unfold mercuryGR; constructor <;> norm_num

theorem newton_excluded : ¬ (pm 42.98 0.04).mem 0 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem nordstrom_excluded : ¬ (pm 42.98 0.04).mem (-mercuryGR / 6) := by
  unfold mercuryGR; rintro ⟨h1, h2⟩; revert h1 h2; norm_num

end WikiPhysics.OrbitalMechanics
