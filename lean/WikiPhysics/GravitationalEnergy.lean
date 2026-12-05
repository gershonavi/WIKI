import WikiPhysics.Basic

/-!
# Gravitational energy

Checks for the Hebrew article "אנרגיה כבידתית":

* the work integral `∫_R^S GMm/r² dr = GMm (1/R − 1/S)` (fundamental theorem of calculus);
  letting `S → ∞` gives `U = −GMm/R`;
* near the surface `ΔU = mgh/(1 + h/R)` exactly, so `mgh` overestimates by the factor
  `1 + h/R` (0.14 % at 8.85 km);
* escape speed from the Earth `√(2GM/R)` between 11.18 and 11.19 km/s;
* uniform sphere: `∫₀^R r⁴ dr = R⁵/5` and `U = −3GM²/(5R)`; the Sun's `3GM²/5R`
  (with the measured `G`, an axiom with an error bar) is 2.27–2.28 × 10⁴¹ J, and dividing by the
  solar luminosity gives the Kelvin–Helmholtz time of 18–19 million years;
* a neutron star of 1.4 M☉ and 12 km: `3GM/(5Rc²)` ≈ 0.10;
* pumped storage: one tonne lifted 100 m stores 0.27 kWh.
-/

namespace WikiPhysics.GravitationalEnergy

open WikiPhysics

/-- The work done by gravity between `R` and `S`. -/
theorem work_integral (GMm R S : ℝ) (hR : 0 < R) (hS : R ≤ S) :
    ∫ r in R..S, GMm / r ^ 2 = GMm * (1 / R - 1 / S) := by
  have hpos : ∀ x ∈ Set.uIcc R S, 0 < x := by
    intro x hx
    rw [Set.uIcc_of_le hS] at hx
    exact lt_of_lt_of_le hR hx.1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r => -GMm * r⁻¹)]
  · ring
  · intro x hx
    have hx0 := (hpos x hx).ne'
    exact ((hasDerivAt_inv hx0).const_mul (-GMm)).congr_deriv (by rw [div_eq_mul_inv]; ring)
  · apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div continuousOn_const (continuousOn_pow 2)
    intro x hx
    exact pow_ne_zero 2 (hpos x hx).ne'

/-- `ΔU = GMm(1/R − 1/(R+h)) = (GMm/R²) h / (1 + h/R)`. -/
theorem delta_U (GMm R h : ℝ) (hR : 0 < R) (hh : 0 ≤ h) :
    GMm * (1 / R - 1 / (R + h)) = GMm / R ^ 2 * h / (1 + h / R) := by
  have : R + h ≠ 0 := by linarith
  have : 1 + h / R ≠ 0 := by positivity
  field_simp <;> ring

/-- Relative overestimate of `mgh` at Mount Everest: `h/R = 8849/6371000`. -/
theorem everest : (0.0013 : ℝ) < 8849 / 6371000 ∧ (8849 : ℝ) / 6371000 < 0.0014 := by norm_num

/-- Escape speed squared `2GM/R` for the Earth (GM = 3.986004418 × 10¹⁴ m³/s²). -/
theorem escape : (11180 : ℝ) ^ 2 < 2 * 3.986004418e14 / 6.371e6 ∧
    2 * 3.986004418e14 / 6.371e6 < (11190 : ℝ) ^ 2 := by norm_num

theorem integral_r4 (R : ℝ) : ∫ r in (0 : ℝ)..R, r ^ 4 = R ^ 5 / 5 := by
  rw [integral_pow]; norm_num

/-- With `M = (4/3)πR³ρ`, `(16/15) π² G ρ² R⁵ = 3GM²/(5R)`. -/
theorem uniform_sphere (G ρ R : ℝ) (hR : R ≠ 0) :
    16 / 15 * Real.pi ^ 2 * G * ρ ^ 2 * R ^ 5 = 3 * G * (4 / 3 * Real.pi * R ^ 3 * ρ) ^ 2 / (5 * R) := by
  field_simp <;> ring

/-- Newtonian constant of gravitation, m³ kg⁻¹ s⁻². -/
axiom G : ℝ
/-- CODATA 2022: 6.67430(15) × 10⁻¹¹. -/
axiom G_bar : (pm 6.67430e-11 0.00015e-11).mem G

/-- The Sun (M = 1.98847 × 10³⁰ kg, R = 6.957 × 10⁸ m): `3GM²/(5R)` in J. -/
theorem sun_binding : 2.27e41 < 3 * G * 1.98847e30 ^ 2 / (5 * 6.957e8) ∧
    3 * G * 1.98847e30 ^ 2 / (5 * 6.957e8) < 2.28e41 := by
  obtain ⟨h1, h2⟩ := G_bar
  norm_num at h1 h2
  constructor <;> nlinarith

/-- Kelvin–Helmholtz time `2.27–2.28 × 10⁴¹ J / 3.828 × 10²⁶ W`, in years of 3.156 × 10⁷ s. -/
theorem kelvin_helmholtz : (18e6 : ℝ) < 2.27e41 / 3.828e26 / 3.156e7 ∧
    (2.28e41 : ℝ) / 3.828e26 / 3.156e7 < 19e6 := by norm_num

/-- Neutron star: `0.6 · GM/(R c²)` with GM = 1.4 × 1.32712 × 10²⁰ and R = 12 km. -/
theorem neutron_star : 0.10 < 0.6 * (1.4 * 1.32712e20) / (1.2e4 * c ^ 2) ∧
    0.6 * (1.4 * 1.32712e20) / (1.2e4 * c ^ 2) < 0.11 := by
  unfold c; norm_num

/-- Pumped storage: `1000 kg · 9.81 · 100 m = 981 kJ = 0.2725 kWh`. -/
theorem pumped_storage : (1000 : ℝ) * 9.81 * 100 = 981000 ∧ (981000 : ℝ) / 3.6e6 = 0.2725 := by norm_num

end WikiPhysics.GravitationalEnergy
