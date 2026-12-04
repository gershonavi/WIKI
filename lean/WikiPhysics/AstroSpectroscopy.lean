import WikiPhysics.Basic

/-!
# ספקטרוסקופיה אסטרונומית (Astronomical spectroscopy)

Wien's law for the Sun, the solar radius from luminosity and temperature, the 21 cm line,
Doppler velocities, and grating resolving power.
-/

namespace WikiPhysics.AstroSpectroscopy
open WikiPhysics

/-- Wien displacement constant `b = hc/(x k_B)` with `x = 4.965114…`, m·K (CODATA 2022). -/
def b : ℝ := 2.897771955e-3

/-- A peak at 502 nm means a surface temperature of about 5772 K. -/
theorem wien_sun : 5772 < b / 502e-9 ∧ b / 502e-9 < 5773 := by
  unfold b
  constructor <;> norm_num

/-- Stefan–Boltzmann constant (CODATA 2022, from exact constants), W m⁻² K⁻⁴. -/
def σ : ℝ := 5.670374419e-8

/-- Solar radius from `L = 4π R² σ T⁴` with the IAU nominal luminosity 3.828 × 10²⁶ W and
T = 5772 K: `R² = L/(4π σ T⁴)` lies between (6.95 × 10⁸)² and (6.97 × 10⁸)² m². -/
theorem sun_radius :
    (6.95e8 : ℝ) ^ 2 * (4 * Real.pi * σ * 5772 ^ 4) < 3.828e26 ∧
    3.828e26 < (6.97e8 : ℝ) ^ 2 * (4 * Real.pi * σ * 5772 ^ 4) := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  unfold σ
  constructor <;> nlinarith

/-- The hydrogen hyperfine line, 1420.405751768 MHz, has wavelength c/f ≈ 21.106 cm. -/
theorem hi_line : 0.21106 < c / 1420.405751768e6 ∧ c / 1420.405751768e6 < 0.21107 := by
  unfold c
  constructor <;> norm_num

/-- Its photon energy is only about 5.87 μeV. -/
theorem hi_energy : 5.87e-6 < h * 1420.405751768e6 / e ∧ h * 1420.405751768e6 / e < 5.88e-6 := by
  unfold h e
  constructor <;> norm_num

/-- Doppler: Hα (656.281 nm) observed at 656.381 nm means a recession of `c Δλ/λ ≈ 45.7` km/s. -/
theorem halpha_doppler : 45.6e3 < c * 0.100 / 656.281 ∧ c * 0.100 / 656.281 < 45.7e3 := by
  unfold c
  constructor <;> norm_num

/-- Redshift: `1 + z = λ_obs/λ_emit = f_emit/f_obs`. -/
theorem redshift_forms (le lo : ℝ) (hle : le ≠ 0) : 1 + (lo - le) / le = lo / le := by
  rw [sub_div, div_self hle]
  ring

/-- Grating, 600 lines/mm: first order at 500 nm has `sin θ = λ/d = 0.3`; 10 cm of grating
(60 000 lines) resolves `λ/R = 500/60000 ≈ 0.0083` nm — about 70 times finer than the 0.597 nm
split of the sodium D lines. -/
theorem grating : (500e-9 : ℝ) / (1e-3 / 600) = 0.3 ∧ (500 : ℝ) / 60000 < 0.597 / 70 := by
  constructor <;> norm_num

/-- [O III] 500.7 nm ("nebulium"): photons of about 2.476 eV. -/
theorem nebulium : 2.47 < h * c / e / 500.7e-9 ∧ h * c / e / 500.7e-9 < 2.48 := by
  unfold h c e
  constructor <;> norm_num

end WikiPhysics.AstroSpectroscopy
