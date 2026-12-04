import WikiPhysics.Basic

/-!
# פס בליעה (Absorption band)

Photon energy ↔ wavelength, the radio absorption lines of water vapour and oxygen,
thermal populations at microwave frequencies, the Lorentzian line width, the Doppler
width, and the Beer–Lambert law.
-/

namespace WikiPhysics.AbsorptionBand
open WikiPhysics

/-- `hc/e` in eV·nm: a photon of wavelength λ (nm) has energy 1239.84/λ eV. -/
theorem hc_eV_nm : 1239.8 < h * c / e * 1e9 ∧ h * c / e * 1e9 < 1239.9 := by
  unfold h c e
  constructor <;> norm_num

/-- The ozone Hartley maximum at 255 nm: photons of about 4.86 eV. -/
theorem hartley_energy : 4.85 < h * c / e / 255e-9 ∧ h * c / e / 255e-9 < 4.87 := by
  unfold h c e
  constructor <;> norm_num

/-- Water-vapour line at 22.235 GHz: wavelength c/f ≈ 1.348 cm. -/
theorem water_line_wavelength : 1.348e-2 < c / 22.235e9 ∧ c / 22.235e9 < 1.349e-2 := by
  unfold c
  constructor <;> norm_num

/-- Oxygen absorption near 60 GHz: wavelength about 5 mm. -/
theorem oxygen_60GHz : 4.99e-3 < c / 60e9 ∧ c / 60e9 < 5.0e-3 := by
  unfold c
  constructor <;> norm_num

/-- At 300 K, `hν/kT` for the 22.235 GHz line is only about 0.0036: the two levels are almost
equally populated, so the net absorption ∝ `1 − e^{−hν/kT}` ≈ `hν/kT` is small. -/
theorem water_line_boltzmann : 0.0035 < h * 22.235e9 / (kB * 300) ∧
    h * 22.235e9 / (kB * 300) < 0.0036 := by
  unfold h kB
  constructor <;> norm_num

/-- Lorentzian profile `L(x) = (Γ/2)² / ((x−x₀)² + (Γ/2)²)`: at `x = x₀ ± Γ/2` it is half its
peak value, so `Γ` is the full width at half maximum. -/
theorem lorentz_half_max (x₀ Γ : ℝ) (hΓ : Γ ≠ 0) :
    (Γ / 2) ^ 2 / ((x₀ + Γ / 2 - x₀) ^ 2 + (Γ / 2) ^ 2) = 1 / 2 := by
  have : (x₀ + Γ / 2 - x₀) ^ 2 + (Γ / 2) ^ 2 = 2 * (Γ / 2) ^ 2 := by ring
  rw [this]
  have h2 : (Γ / 2) ^ 2 ≠ 0 := pow_ne_zero 2 (div_ne_zero hΓ two_ne_zero)
  rw [div_eq_iff (mul_ne_zero two_ne_zero h2)]
  ring

/-- Doppler width of the O₂ A-band at 300 K: `(Δν/ν)² = 8 k T ln 2 / (m c²)` with
`m = 32 u`, between 4.7 × 10⁻¹² and 4.9 × 10⁻¹² (so Δν/ν ≈ 2.2 × 10⁻⁶). -/
theorem doppler_O2 : 4.7e-12 < 8 * kB * 300 * Real.log 2 / (32 * 1.66053907e-27 * c ^ 2) ∧
    8 * kB * 300 * Real.log 2 / (32 * 1.66053907e-27 * c ^ 2) < 4.9e-12 := by
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  unfold kB c
  have hpos : (0 : ℝ) < 32 * 1.66053907e-27 * 299792458 ^ 2 := by norm_num
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

/-- Beer–Lambert: `I(x) = I₀ e^{−α x}` solves `dI/dx = −α I`. -/
theorem beer_lambert (I₀ α x : ℝ) :
    HasDerivAt (fun y => I₀ * Real.exp (-α * y)) (-α * (I₀ * Real.exp (-α * x))) x := by
  have := (((hasDerivAt_id x).const_mul (-α)).exp).const_mul I₀
  convert this using 1
  simp only [id, mul_one]
  ring

/-- Rotational lines `ν_J = 2B(J+1)` are equally spaced by `2B`. -/
theorem rotational_spacing (B J : ℝ) : 2 * B * (J + 1 + 1) - 2 * B * (J + 1) = 2 * B := by ring

end WikiPhysics.AbsorptionBand
