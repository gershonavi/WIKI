import WikiPhysics.Basic

/-!
# Brunt–Väisälä frequency (תדירות ברנט–וייסלה)

**No experimental axiom.** The article's numbers are evaluated for the US Standard
Atmosphere 1976, which is a reference model (a convention), not a measurement; the ocean
example uses an illustrative density gradient. Exact checks:
* a displaced parcel `ζ(t) = A cos(N t)` solves `ζ'' = −N² ζ` (two `HasDerivAt` steps);
* potential temperature: with hydrostatic balance `p' = −p g/(R T)` and `κ = R/c_p`,
  `θ'/θ = T'/T − κ p'/p = (T' + g/c_p)/T`, so `N² = (g/T)(dT/dz + g/c_p)`;
* an isothermal layer has `N² = g²/(c_p T)`;
* internal-wave dispersion `ω² = N² k²/(k² + m²) ≤ N²`;
* standard troposphere (`T = 288.15 K`, `dT/dz = −6.5 K/km`, `g = 9.80665`,
  `c_p = 3.5 · 287.05287`): `1.109e-4 < N² < 1.110e-4 s⁻²` and the buoyancy period
  `2π/N` lies between 590 s and 600 s;
* lee-wave wavelength `2πU/N` for `U = 10 m/s`, `N = 0.01 s⁻¹`: between 6280 and 6290 m.
-/

namespace WikiPhysics.BruntVaisalaFrequency

open Real

theorem parcel_oscillation (A N t : ℝ) :
    HasDerivAt (fun s => -(A * N * Real.sin (N * s))) (-N ^ 2 * (A * Real.cos (N * t))) t ∧
    HasDerivAt (fun s => A * Real.cos (N * s)) (-(A * N * Real.sin (N * t))) t := by
  constructor
  · have h1 : HasDerivAt (fun s => N * s) N t := by
      simpa using (hasDerivAt_id t).const_mul N
    have h2 := (h1.sin).const_mul (A * N)
    have h3 := h2.neg
    convert h3 using 1
    · funext s; ring
    · ring
  · have h1 : HasDerivAt (fun s => N * s) N t := by
      simpa using (hasDerivAt_id t).const_mul N
    have h2 := (h1.cos).const_mul A
    convert h2 using 1
    ring

/-- `d ln θ / dz = (dT/dz + g/c_p)/T` from hydrostatic balance. -/
theorem potential_temperature_gradient (T p dT g R cp : ℝ) (hT : T ≠ 0) (hp : p ≠ 0)
    (hR : R ≠ 0) (hc : cp ≠ 0) :
    dT / T - (R / cp) * ((-(p * g / (R * T))) / p) = (dT + g / cp) / T := by
  field_simp
  ring

theorem isothermal (g T cp : ℝ) (hT : T ≠ 0) : g / T * (0 + g / cp) = g ^ 2 / (cp * T) := by
  rw [zero_add, div_mul_div_comm, sq, mul_comm T cp]

theorem dispersion_le (N k m : ℝ) (hk : k ≠ 0) :
    N ^ 2 * k ^ 2 / (k ^ 2 + m ^ 2) ≤ N ^ 2 := by
  have hpos : 0 < k ^ 2 + m ^ 2 := by positivity
  rw [div_le_iff₀ hpos]
  nlinarith [sq_nonneg N, sq_nonneg m, mul_nonneg (sq_nonneg N) (sq_nonneg m)]

noncomputable def N2trop : ℝ := 9.80665 / 288.15 * (-0.0065 + 9.80665 / (3.5 * 287.05287))

theorem N2trop_bounds : (1.109e-4:ℝ) < N2trop ∧ N2trop < 1.110e-4 := by
  unfold N2trop; constructor <;> norm_num

/-- Buoyancy period squared `(2π/N)² = 4π²/N²` between 590² and 600². -/
theorem period_trop : (590:ℝ) ^ 2 < 4 * π ^ 2 / N2trop ∧ 4 * π ^ 2 / N2trop < (600:ℝ) ^ 2 := by
  have h1 := Real.pi_gt_d2
  have h2 := Real.pi_lt_d2
  have hN := N2trop_bounds
  have hpos : 0 < N2trop := by linarith [hN.1]
  have hp1 : (3.14:ℝ) ^ 2 < π ^ 2 := by nlinarith
  have hp2 : π ^ 2 < (3.15:ℝ) ^ 2 := by nlinarith
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

theorem lee_wavelength : (6280:ℝ) < 2 * π * 10 / 0.01 ∧ 2 * π * 10 / 0.01 < 6290 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith

end WikiPhysics.BruntVaisalaFrequency
