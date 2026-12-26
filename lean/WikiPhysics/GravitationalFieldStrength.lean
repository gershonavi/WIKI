import WikiPhysics.Basic

/-!
# Gravitational field strength (עוצמת שדה הכבידה)

* **Measured inputs (published bars).** Earth's geocentric gravitational constant
  `GM = 3.986004418(8) × 10¹⁴ m³/s²` (IERS Conventions 2010) and the Newtonian constant
  `G = 6.67430(15) × 10⁻¹¹ m³ kg⁻¹ s⁻²` (CODATA 2022) are axioms with their published bars.
* **"Measured" local g (our bars).** Sea-level gravity at the equator `9.7803 m/s²` and at the
  poles `9.8322 m/s²` (the normal-gravity values of the WGS 84 ellipsoid, rounded). Real stations
  differ from these by gravity anomalies, so the bar `± 0.001 m/s²` is **ours**, not published.
* **Theory.** For an oblate rotating Earth, to first order in `J₂` and in the rotation,
  `g_eq = GM/a² · (1 + 3J₂/2) − ω²a` and `g_pole = GM/b² · (1 − 3J₂ (a/b)²)`, with the
  WGS 84 semi-axes `a, b`, the IERS rotation rate `ω` and `J₂ = 1.08263 × 10⁻³` taken as exact
  inputs (definitions). `equator_within_error_bar` and `pole_within_error_bar` prove both lie in
  the bars. `sphere_outside_equator_bar` and `sphere_outside_pole_bar` prove that a non-rotating
  spherical Earth (`GM/R²` with the mean radius) fits neither.
* **Other checks.** Earth's mass `GM/G` lies in (5.971, 5.974) × 10²⁴ kg; the field at the
  ISS altitude; the free-air gradient `2GM/R³`; the core–mantle boundary field of a two-layer
  Earth (core mass taken as 0.325 of the total, an approximate input); the uniform-sphere interior
  at half radius; the Cavendish sphere; the Moon's surface field; and the shell-theorem integral
  `∫ (1 + (r² − R²)/s²) ds` outside (= 4R) and inside (= 0) the shell, as exact algebra.
* **Not checked.** The shell integral itself (only its antiderivative values), Gauss's law,
  higher harmonics beyond `J₂` and gravity anomalies.
-/

namespace WikiPhysics.GravitationalFieldStrength
open WikiPhysics

noncomputable section

/-! ## Measured inputs -/

/-- Earth's geocentric gravitational constant, m³/s². -/
axiom GM : ℝ
/-- IERS 2010: GM = 3.986004418(8) × 10¹⁴ m³/s². -/
axiom GM_bar : (pm 3.986004418e14 8e5).mem GM

/-- Newtonian constant of gravitation, m³ kg⁻¹ s⁻². -/
axiom Gc : ℝ
/-- CODATA 2022: G = 6.67430(15) × 10⁻¹¹. -/
axiom G_bar : (pm 6.67430e-11 1.5e-15).mem Gc

/-- Sea-level gravity at the equator, m/s² (our bar). -/
axiom gEqMeas : ℝ
axiom gEq_bar : (pm 9.7803 0.001).mem gEqMeas

/-- Sea-level gravity at the poles, m/s² (our bar). -/
axiom gPoleMeas : ℝ
axiom gPole_bar : (pm 9.8322 0.001).mem gPoleMeas

/-! ## Theory -/

/-- WGS 84 equatorial radius, m. -/
def aEq : ℝ := 6378137
/-- WGS 84 polar radius, m. -/
def bPol : ℝ := 6356752.3
/-- Mean radius, m. -/
def Rm : ℝ := 6371000
/-- Earth's rotation rate, rad/s. -/
def omegaE : ℝ := 7.292115e-5
/-- Dynamical form factor. -/
def J2 : ℝ := 1.08263e-3

/-- Gravity at the equator: monopole + J₂ − centrifugal. -/
def gEq : ℝ := GM / aEq ^ 2 * (1 + 3 / 2 * J2) - omegaE ^ 2 * aEq
/-- Gravity at the pole: monopole − J₂ term (no centrifugal term on the axis). -/
def gPole : ℝ := GM / bPol ^ 2 * (1 - 3 * J2 * (aEq / bPol) ^ 2)
/-- A non-rotating spherical Earth. -/
def gSphere : ℝ := GM / Rm ^ 2

theorem equator_within_error_bar : (pm 9.7803 0.001).mem gEq := by
  show 9.7803 - 0.001 ≤ gEq ∧ gEq ≤ 9.7803 + 0.001
  have h1 : 3.986004418e14 - 8e5 ≤ GM := GM_bar.1
  have h2 : GM ≤ 3.986004418e14 + 8e5 := GM_bar.2
  unfold gEq aEq J2 omegaE
  constructor <;> norm_num <;> linarith

theorem pole_within_error_bar : (pm 9.8322 0.001).mem gPole := by
  show 9.8322 - 0.001 ≤ gPole ∧ gPole ≤ 9.8322 + 0.001
  have h1 : 3.986004418e14 - 8e5 ≤ GM := GM_bar.1
  have h2 : GM ≤ 3.986004418e14 + 8e5 := GM_bar.2
  unfold gPole aEq bPol J2
  constructor <;> norm_num <;> linarith

theorem sphere_bounds : (9.8202 : ℝ) < gSphere ∧ gSphere < 9.8203 := by
  have h1 : 3.986004418e14 - 8e5 ≤ GM := GM_bar.1
  have h2 : GM ≤ 3.986004418e14 + 8e5 := GM_bar.2
  unfold gSphere Rm
  constructor <;> norm_num <;> linarith

theorem sphere_outside_equator_bar : ¬ (pm 9.7803 0.001).mem gSphere := by
  have := sphere_bounds.1
  intro h
  have h2 : gSphere ≤ 9.7803 + 0.001 := h.2
  linarith

theorem sphere_outside_pole_bar : ¬ (pm 9.8322 0.001).mem gSphere := by
  have := sphere_bounds.2
  intro h
  have h1 : 9.8322 - 0.001 ≤ gSphere := h.1
  linarith

/-- Standard gravity g_n = 9.80665 m/s² (exact by definition) lies between the two. -/
def gn : ℝ := 9.80665

theorem gn_between : gEq < gn ∧ gn < gPole := by
  have e2 : gEq ≤ 9.7803 + 0.001 := equator_within_error_bar.2
  have p1 : 9.8322 - 0.001 ≤ gPole := pole_within_error_bar.1
  unfold gn
  constructor <;> linarith

/-- Earth's mass M = GM/G. -/
theorem earth_mass : (5.971e24 : ℝ) < GM / Gc ∧ GM / Gc < 5.974e24 := by
  have h1 : 3.986004418e14 - 8e5 ≤ GM := GM_bar.1
  have h2 : GM ≤ 3.986004418e14 + 8e5 := GM_bar.2
  have k1 : 6.67430e-11 - 1.5e-15 ≤ Gc := G_bar.1
  have k2 : Gc ≤ 6.67430e-11 + 1.5e-15 := G_bar.2
  have hG : 0 < Gc := by linarith
  constructor
  · rw [lt_div_iff₀ hG]; linarith
  · rw [div_lt_iff₀ hG]; linarith

/-- Field at altitude h above the mean sphere. -/
def gAlt (hgt : ℝ) : ℝ := GM / (Rm + hgt) ^ 2

theorem iss_field : (8.69 : ℝ) < gAlt 400000 ∧ gAlt 400000 < 8.70 := by
  have h1 : 3.986004418e14 - 8e5 ≤ GM := GM_bar.1
  have h2 : GM ≤ 3.986004418e14 + 8e5 := GM_bar.2
  unfold gAlt Rm
  constructor <;> norm_num <;> linarith

theorem everest_field : (9.7929 : ℝ) < gAlt 8848 ∧ gAlt 8848 < 9.7932 := by
  have h1 : 3.986004418e14 - 8e5 ≤ GM := GM_bar.1
  have h2 : GM ≤ 3.986004418e14 + 8e5 := GM_bar.2
  unfold gAlt Rm
  constructor <;> norm_num <;> linarith

/-- Free-air gradient 2GM/R³, s⁻². -/
theorem free_air_gradient : (3.082e-6 : ℝ) < 2 * GM / Rm ^ 3 ∧ 2 * GM / Rm ^ 3 < 3.084e-6 := by
  have h1 : 3.986004418e14 - 8e5 ≤ GM := GM_bar.1
  have h2 : GM ≤ 3.986004418e14 + 8e5 := GM_bar.2
  unfold Rm
  constructor <;> norm_num <;> linarith

/-- Two-layer Earth: field at the core–mantle boundary (r = 3480 km), core = 0.325 M. -/
theorem cmb_field : (10.69 : ℝ) < 0.325 * GM / 3.48e6 ^ 2 ∧ 0.325 * GM / 3.48e6 ^ 2 < 10.71 := by
  have h1 : 3.986004418e14 - 8e5 ≤ GM := GM_bar.1
  have h2 : GM ≤ 3.986004418e14 + 8e5 := GM_bar.2
  constructor <;> norm_num <;> linarith

/-- Uniform sphere: g(r) = GM r / R³. -/
def gInside (r : ℝ) : ℝ := GM * r / Rm ^ 3

theorem inside_half_radius : gInside (Rm / 2) = gSphere / 2 := by
  have hR : Rm ≠ 0 := by unfold Rm; norm_num
  unfold gInside gSphere
  first | (field_simp; ring) | field_simp

theorem inside_half_value : (4.910 : ℝ) < gInside (Rm / 2) ∧ gInside (Rm / 2) < 4.911 := by
  rw [inside_half_radius]
  have := sphere_bounds
  constructor <;> linarith [this.1, this.2]

/-- Cavendish: a 158 kg lead sphere seen from 0.23 m. -/
theorem cavendish_field : (1.99e-7 : ℝ) < Gc * 158 / 0.23 ^ 2 ∧ Gc * 158 / 0.23 ^ 2 < 1.997e-7 := by
  have k1 : 6.67430e-11 - 1.5e-15 ≤ Gc := G_bar.1
  have k2 : Gc ≤ 6.67430e-11 + 1.5e-15 := G_bar.2
  constructor <;> norm_num <;> linarith

/-- Moon: GM_Moon = 4.9048695 × 10¹² m³/s² (input), radius 1737.4 km. -/
theorem moon_field : (1.624 : ℝ) < 4.9048695e12 / 1.7374e6 ^ 2 ∧
    (4.9048695e12 : ℝ) / 1.7374e6 ^ 2 < 1.626 := by
  constructor <;> norm_num

/-! ## Shell theorem: values of the antiderivative of 1 + (r² − R²)/s² -/

/-- Outside (r > R > 0): s runs from r − R to r + R, total 4R. -/
theorem shell_outside (r R : ℝ) (hR : 0 < R) (hr : R < r) :
    ((r + R) - (r - R)) + (r ^ 2 - R ^ 2) * (1 / (r - R) - 1 / (r + R)) = 4 * R := by
  have h1 : r - R ≠ 0 := by linarith
  have h2 : r + R ≠ 0 := by linarith
  first | (field_simp; ring) | field_simp

/-- Inside (0 < r < R): s runs from R − r to R + r, total 0. -/
theorem shell_inside (r R : ℝ) (hr : 0 < r) (hR : r < R) :
    ((R + r) - (R - r)) + (r ^ 2 - R ^ 2) * (1 / (R - r) - 1 / (R + r)) = 0 := by
  have h1 : R - r ≠ 0 := by linarith
  have h2 : R + r ≠ 0 := by linarith
  first | (field_simp; ring) | field_simp

/-- The worked numbers: R = 1, r = 2 gives 4; R = 1, r = 1/2 gives 0. -/
theorem shell_numbers :
    ((3 : ℝ) - 1) + 3 * (1 / 1 - 1 / 3) = 4 ∧
    ((1.5 : ℝ) - 0.5) + (-0.75) * (1 / 0.5 - 1 / 1.5) = 0 := by
  constructor <;> norm_num

end

end WikiPhysics.GravitationalFieldStrength
