import WikiPhysics.Basic

/-!
# מכניקת מגע — Hertz, flat punch, JKR, DMT

* Hertz sphere: with `d = a²/R` and `F = (4/3) E* a³/R` (equivalently `F = (4/3)E* R^{1/2} d^{3/2}`):
  `a³ = 3FR/(4E*)`, `p₀ = 3F/(2πa²) = 2E*a/(πR)`, `d = (9F²/(16E*²R))^{1/3}` (checked as `d³ = …`).
* Flat punch: `F = 2E*Rd`, `p₀ = F/(2πR²) = E*d/(πR)`.
* JKR (`2γ = Δγ` total surface energy): at `F = −3πγR` the square root vanishes and
  `a_c³ = 9πγR²/(4E*)`, a quarter of the zero-load value `9πγR²/E*`.
* At the JKR pull-off point `√(2πa_cΔγ/E*) = 4a_c²/(3R)`, so the approach there is `−a_c²/(3R)`.
* Pull-off ratio JKR / DMT = (3/2)/2 = 3/4.
* Steel on steel (`E = 210 GPa`, `ν = 0.3`): `E* = E/(2(1−ν²)) ≈ 115.4 GPa`.
-/

namespace WikiPhysics.ContactMechanics
open WikiPhysics

section Hertz
variable (E R a : ℝ) (hE : E ≠ 0) (hR : R ≠ 0) (ha : a ≠ 0)

/-- Force in terms of contact radius. -/
noncomputable def F : ℝ := 4 / 3 * E * a ^ 3 / R
/-- Indentation depth. -/
noncomputable def d : ℝ := a ^ 2 / R

include hE hR in
theorem hertz_radius : a ^ 3 = 3 * F E R a * R / (4 * E) := by
  unfold F; field_simp <;> ring

include hR ha in
theorem hertz_p0 : 3 * F E R a / (2 * Real.pi * a ^ 2) = 2 * E * a / (Real.pi * R) := by
  unfold F
  have := Real.pi_pos.ne'
  field_simp <;> ring

include hE hR in
/-- `d³ = 9F²/(16E*²R)`. -/
theorem hertz_depth : d R a ^ 3 = 9 * F E R a ^ 2 / (16 * E ^ 2 * R) := by
  unfold d F; field_simp <;> ring

/-- Force–depth law: `F² = (16/9) E*² R d³`, i.e. `F = (4/3)E* R^{1/2} d^{3/2}`. -/
theorem hertz_force_depth (hR' : R ≠ 0) : F E R a ^ 2 = 16 / 9 * E ^ 2 * R * d R a ^ 3 := by
  unfold F d; field_simp <;> ring

end Hertz

/-- Flat punch: `p₀ = F/(2πR²)` with `F = 2E*Rd` gives `E*d/(πR)`. -/
theorem punch_p0 (E R d : ℝ) (hR : R ≠ 0) :
    2 * E * R * d / (2 * Real.pi * R ^ 2) = E * d / (Real.pi * R) := by
  have := Real.pi_pos.ne'
  field_simp <;> ring

/-- JKR: at `F = −3πγR` the discriminant `12γπRF + (6γπR)²` vanishes. -/
theorem jkr_discriminant (γ R : ℝ) :
    12 * γ * Real.pi * R * (-3 * γ * Real.pi * R) + (6 * γ * Real.pi * R) ^ 2 = 0 := by ring

/-- JKR contact radius at pull-off and at zero load. -/
theorem jkr_critical_radius (γ R E : ℝ) (hE : E ≠ 0) :
    3 * R / (4 * E) * (-3 * γ * Real.pi * R + 6 * γ * Real.pi * R) = 9 * Real.pi * γ * R ^ 2 / (4 * E) := by
  field_simp <;> ring

theorem jkr_zero_load (γ R E : ℝ) (hE : E ≠ 0) :
    3 * R / (4 * E) * (0 + 6 * γ * Real.pi * R + 6 * γ * Real.pi * R) = 9 * Real.pi * γ * R ^ 2 / E := by
  field_simp <;> ring

/-- At JKR pull-off (`a_c³ = 9πR²Δγ/(8E*)`): `2πa_cΔγ/E* = (4a_c²/(3R))²`. -/
theorem jkr_pulloff_approach (a R Δγ E : ℝ) (hR : R ≠ 0) (hE : E ≠ 0)
    (hac : a ^ 3 = 9 * Real.pi * R ^ 2 * Δγ / (8 * E)) :
    2 * Real.pi * a * Δγ / E = (4 * a ^ 2 / (3 * R)) ^ 2 := by
  have hpi := Real.pi_pos.ne'
  have hΔ : Δγ / E = 8 * a ^ 3 / (9 * Real.pi * R ^ 2) := by
    rw [hac]; field_simp <;> ring
  calc 2 * Real.pi * a * Δγ / E = 2 * Real.pi * a * (Δγ / E) := by ring
    _ = 2 * Real.pi * a * (8 * a ^ 3 / (9 * Real.pi * R ^ 2)) := by rw [hΔ]
    _ = (4 * a ^ 2 / (3 * R)) ^ 2 := by field_simp <;> ring

/-- Pull-off forces: JKR `(3/2)πRΔγ`, DMT `2πRΔγ`, ratio 3/4. -/
theorem pulloff_ratio (R Δγ : ℝ) (h : R * Δγ ≠ 0) :
    (3 / 2 * Real.pi * R * Δγ) / (2 * Real.pi * R * Δγ) = 3 / 4 := by
  have := Real.pi_pos.ne'
  have hR : R ≠ 0 := left_ne_zero_of_mul h
  have hΔ : Δγ ≠ 0 := right_ne_zero_of_mul h
  field_simp <;> ring

/-- Steel–steel effective modulus (GPa): `210 / (2·(1 − 0.3²)) ∈ (115.3, 115.4)`. -/
theorem steel_Estar : (115.3 : ℝ) < 210 / (2 * (1 - 0.3 ^ 2)) ∧ 210 / (2 * (1 - 0.3 ^ 2)) < (115.4 : ℝ) := by
  constructor <;> norm_num

/-- Rough contact: with `A = κF/(E* h')` and `κ = 2`, the mean pressure is `E* h'/2`. -/
theorem rough_mean_pressure (F E h : ℝ) (hF : F ≠ 0) (hE : E ≠ 0) (hh : h ≠ 0) :
    F / (2 * F / (E * h)) = E * h / 2 := by
  field_simp <;> ring

end WikiPhysics.ContactMechanics
