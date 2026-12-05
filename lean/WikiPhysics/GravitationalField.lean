import WikiPhysics.Basic

/-!
# Gravitational field

Checks for the Hebrew article "שדה כבידה":

* Gauss's law for a sphere: `g(r) · 4πr² = 4πG M_inside`; for a uniform sphere
  `M_inside = M r³/R³`, so `g = GMr/R³` inside, matching `GM/R²` at the surface;
* the Earth–Moon neutral point `x = d/(1 + √(M_moon/M_earth))` satisfies
  `GM_E/x² = GM_M/(d − x)²`; numerically 345–347 thousand km from the Earth;
* surface field `GM/R²` of the Earth 9.81–9.83 m/s²;
* tides: `GM/(d − r)² − GM/d² = GM r (2d − r)/(d²(d − r)²)` (exact), ≈ `2GMr/d³`; the Moon's
  tidal acceleration on the Earth's surface is 1.09–1.11 × 10⁻⁶ m/s², and the Moon/Sun tidal
  ratio `(M_M/M_S)(d_S/d_M)³` is 2.1–2.2.
-/

namespace WikiPhysics.GravitationalField

open WikiPhysics

/-- Gauss: `g · 4πr² = 4πG M (r/R)³` gives `g = G M r/R³`. -/
theorem uniform_inside (G M R r : ℝ) (hR : R ≠ 0) (hr : r ≠ 0) :
    (4 * Real.pi * G * (M * r ^ 3 / R ^ 3)) / (4 * Real.pi * r ^ 2) = G * M * r / R ^ 3 := by
  have hp := Real.pi_pos.ne'
  field_simp <;> ring

/-- Continuity at the surface. -/
theorem surface_match (G M R : ℝ) (hR : R ≠ 0) : G * M * R / R ^ 3 = G * M / R ^ 2 := by
  field_simp <;> ring

/-- The neutral point: with `q = √(M_M/M_E)`, `x = d/(1+q)` and `d − x = q d/(1+q)`,
so `(d − x)/x = q` and `GM_E/x² = GM_M/(d−x)²` iff `(d−x)²/x² = M_M/M_E`. -/
theorem neutral_point (d q : ℝ) (hq : 0 < q) (hd : 0 < d) :
    (d - d / (1 + q)) / (d / (1 + q)) = q := by
  have : (1 + q) ≠ 0 := by linarith
  have : d ≠ 0 := hd.ne'
  field_simp <;> ring

/-- `√(4.9028e12/3.986004418e14)` is between 0.1108 and 0.1110, so `x` is 345–347 thousand km. -/
theorem neutral_number : (0.1108 : ℝ) ^ 2 < 4.9028e12 / 3.986004418e14 ∧
    4.9028e12 / 3.986004418e14 < (0.1110 : ℝ) ^ 2 ∧
    (345e6 : ℝ) < 3.844e8 / (1 + 0.1110) ∧ (3.844e8 : ℝ) / (1 + 0.1108) < 347e6 := by norm_num

theorem surface_g : (9.81 : ℝ) < 3.986004418e14 / 6.371e6 ^ 2 ∧
    (3.986004418e14 : ℝ) / 6.371e6 ^ 2 < 9.83 := by norm_num

/-- Exact tidal difference. -/
theorem tidal_exact (GM d r : ℝ) (hd : d ≠ 0) (hdr : d - r ≠ 0) :
    GM / (d - r) ^ 2 - GM / d ^ 2 = GM * r * (2 * d - r) / (d ^ 2 * (d - r) ^ 2) := by
  field_simp <;> ring

/-- Moon's tidal acceleration `2 GM r / d³` at the Earth's surface. -/
theorem moon_tide : 1.09e-6 < 2 * 4.9028e12 * 6.371e6 / (3.844e8 : ℝ) ^ 3 ∧
    2 * 4.9028e12 * 6.371e6 / (3.844e8 : ℝ) ^ 3 < 1.11e-6 := by norm_num

/-- Moon/Sun tidal ratio. -/
theorem tide_ratio : (2.1 : ℝ) < 7.342e22 / 1.989e30 * (1.496e11 / 3.844e8) ^ 3 ∧
    (7.342e22 : ℝ) / 1.989e30 * (1.496e11 / 3.844e8) ^ 3 < 2.2 := by norm_num

end WikiPhysics.GravitationalField
