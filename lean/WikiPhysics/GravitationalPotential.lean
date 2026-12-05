import WikiPhysics.Basic

/-!
# Gravitational potential

Checks for the Hebrew article "פוטנציאל כבידתי":

* inside a uniform sphere `V(r) = GM(r² − 3R²)/(2R³)`: its derivative is `GMr/R³` (the field
  magnitude from Gauss's law), and at `r = R` both `V` and `V'` match `−GM/r` outside;
  `(2/3)πGρ(r² − 3R²)` is the same function when `M = (4/3)πR³ρ`;
* the Legendre generating function to second order: `P₀ = 1`, `P₁ = X`, `P₂ = (3X² − 1)/2`
  (the coefficients of `(1 − 2XZ + Z²)^{−1/2}` up to `Z²`, checked as an identity of the
  expansion of `(1+w)^{−1/2}` with `w = −2XZ + Z²`);
* the table of potential depths: Earth's surface 62.5–62.6 MJ/kg, LEO (400 km) 58.8–58.9, Voyager 1
  23–24 J/kg from the Earth and 7.8 MJ/kg from the Sun, the Earth's orbit 887 MJ/kg from the
  Sun; `|V| = v_esc²/2`;
* gravitational time dilation of GPS clocks: `ΔV/c²` between the surface and an orbit of radius
  26 560 km is 5.29–5.30 × 10⁻¹⁰, i.e. 45.7 µs per day.
-/

namespace WikiPhysics.GravitationalPotential

open WikiPhysics

theorem inside_derivative (GM R r : ℝ) (hR : R ≠ 0) :
    HasDerivAt (fun r => GM * (r ^ 2 - 3 * R ^ 2) / (2 * R ^ 3)) (GM * r / R ^ 3) r := by
  have h := ((hasDerivAt_pow 2 r).sub_const (3 * R ^ 2)).const_mul GM
  have h2 := h.div_const (2 * R ^ 3)
  refine h2.congr_deriv ?_
  push_cast
  field_simp <;> ring

theorem surface_value (GM R : ℝ) (hR : R ≠ 0) : GM * (R ^ 2 - 3 * R ^ 2) / (2 * R ^ 3) = -GM / R := by
  field_simp <;> ring

theorem surface_slope (GM R : ℝ) (hR : R ≠ 0) : GM * R / R ^ 3 = GM / R ^ 2 := by
  field_simp <;> ring

theorem density_form (G ρ R r : ℝ) (hR : R ≠ 0) :
    2 / 3 * Real.pi * G * ρ * (r ^ 2 - 3 * R ^ 2) =
      G * (4 / 3 * Real.pi * R ^ 3 * ρ) * (r ^ 2 - 3 * R ^ 2) / (2 * R ^ 3) := by
  field_simp <;> ring

/-- `(1+w)^{−1/2} ≈ 1 − w/2 + 3w²/8`; with `w = −2XZ + Z²`, up to order `Z²`:
`1 + X Z + (3X² − 1)/2 · Z²` plus terms of order `Z³` and higher. -/
theorem legendre_second_order (X Z : ℝ) :
    1 - (-2 * X * Z + Z ^ 2) / 2 + 3 / 8 * (-2 * X * Z + Z ^ 2) ^ 2
      = 1 + X * Z + (3 * X ^ 2 - 1) / 2 * Z ^ 2 + (-3 / 2 * X * Z ^ 3 + 3 / 8 * Z ^ 4) := by ring

theorem depths :
    (62.5e6 : ℝ) < 3.986004418e14 / 6.371e6 ∧ (3.986004418e14 : ℝ) / 6.371e6 < 62.6e6 ∧
    (58.8e6 : ℝ) < 3.986004418e14 / 6.771e6 ∧ (3.986004418e14 : ℝ) / 6.771e6 < 58.9e6 ∧
    (23 : ℝ) < 3.986004418e14 / 1.7e13 ∧ (3.986004418e14 : ℝ) / 1.7e13 < 24 ∧
    (7.8e6 : ℝ) < 1.32712440018e20 / 1.7e13 ∧ (1.32712440018e20 : ℝ) / 1.7e13 < 7.9e6 ∧
    (887e6 : ℝ) < 1.32712440018e20 / 1.495978707e11 ∧ (1.32712440018e20 : ℝ) / 1.495978707e11 < 888e6 := by
  norm_num

/-- `½ v_esc² = GM/R` when `v_esc² = 2GM/R`. -/
theorem escape_half (GM R : ℝ) : (2 * GM / R) / 2 = GM / R := by ring

/-- GPS: `(GM/R⊕ − GM/r_GPS)/c²` per second, and over a day (86 400 s) in µs. -/
theorem gps_rate :
    5.29e-10 < (3.986004418e14 / 6.371e6 - 3.986004418e14 / 2.656e7) / c ^ 2 ∧
    (3.986004418e14 / 6.371e6 - 3.986004418e14 / 2.656e7) / c ^ 2 < 5.30e-10 ∧
    (45.7 : ℝ) < 5.29e-10 * 86400 * 1e6 ∧ (5.30e-10 : ℝ) * 86400 * 1e6 < 45.8 := by
  unfold c; norm_num

end WikiPhysics.GravitationalPotential
