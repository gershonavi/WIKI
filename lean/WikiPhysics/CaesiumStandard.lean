import WikiPhysics.Basic

/-!
# תקן צזיום — exact consequences of the SI definitions

`Δν_Cs = 9 192 631 770 Hz` (exact), with `c`, `h`, `e`, `k_B` (exact, from `Basic`):

* wavelength `c/Δν ≈ 3.2612 cm`, photon energy `hΔν = 6.09110229711386655 × 10⁻²⁴ J` (exact),
  `≈ 38.0 μeV`, equivalent temperature `hΔν/k_B ≈ 0.441 K`;
* the conversion factors quoted for the ampere and the kelvin;
* 540 THz (the candela frequency) is `60000/1.02140353 ≈ 58 743` times `Δν` (not 6000/…);
* atomic fountain: apex height `gT²/8` and Ramsey linewidth `1/(2T)`.
-/

namespace WikiPhysics.CaesiumStandard
open WikiPhysics

/-- The defining frequency, Hz (exact). -/
def dnu : ℝ := 9192631770

/-- Wavelength: between 3.26122 and 3.26123 cm. -/
theorem wavelength : 0.0326122 < c / dnu ∧ c / dnu < 0.0326123 := by
  unfold c dnu; constructor <;> norm_num

/-- Photon energy, exactly. -/
theorem photon_energy : h * dnu = 6.09110229711386655e-24 := by
  unfold h dnu; norm_num

/-- In electron-volts: about 38.0 μeV. -/
theorem photon_eV : 3.8016e-5 < h * dnu / e ∧ h * dnu / e < 3.8018e-5 := by
  unfold h dnu e; constructor <;> norm_num

/-- Equivalent temperature `hΔν/k_B`: between 0.4411 and 0.4412 K. -/
theorem photon_temperature : 0.4411 < h * dnu / kB ∧ h * dnu / kB < 0.4412 := by
  unfold h dnu kB; constructor <;> norm_num

/-- The ampere factor: `e · Δν = 1.472821982686006218 × 10⁻⁹ A`, so
`1 A = (10⁹ / 1.472821982686006218) e Δν`. -/
theorem ampere_factor : e * dnu = 1.472821982686006218e-9 := by
  unfold e dnu; norm_num

/-- The kelvin factor: `k_B / (hΔν) = 13.80649 / 6.09110229711386655` per kelvin. -/
theorem kelvin_factor : kB / (h * dnu) = 13.80649 / 6.09110229711386655 := by
  unfold kB h dnu; norm_num

/-- The candela frequency: `540 THz / Δν = 60000 / 1.02140353`, about 58 743. -/
theorem candela_ratio : (5.4e14 : ℝ) / dnu = 60000 / 1.02140353 := by
  unfold dnu; norm_num

theorem candela_ratio_value : 58742 < (60000 : ℝ) / 1.02140353 ∧ (60000 : ℝ) / 1.02140353 < 58743 := by
  constructor <;> norm_num

/-- …and `6000/1.02140353 · Δν` would be only 54 THz. -/
theorem candela_wrong : (6000 / 1.02140353 : ℝ) * dnu = 5.4e13 := by
  unfold dnu; norm_num

/-! ### Atomic fountain -/

/-- A ball tossed up for a total flight time `T` reaches `h = g(T/2)²/2 = gT²/8`. -/
theorem apex (g T : ℝ) : g * (T / 2) ^ 2 / 2 = g * T ^ 2 / 8 := by ring

/-- For `T = 1 s`: 1.226 m. -/
theorem apex_1s : (9.81 : ℝ) * 1 ^ 2 / 8 = 1.22625 := by norm_num

/-- Ramsey linewidth `1/(2T)` with `T = 0.5 s` between the two cavity passages: 1 Hz,
so the line quality factor `Δν / 1 Hz` is about `9.19 × 10⁹`. -/
theorem ramsey : (1 : ℝ) / (2 * 0.5) = 1 ∧ dnu / 1 = 9192631770 := by
  unfold dnu; constructor <;> norm_num

/-- A second is 9 192 631 770 periods: one period lasts about 108.8 ps. -/
theorem period : 1.0878e-10 < 1 / dnu ∧ 1 / dnu < 1.0879e-10 := by
  unfold dnu; constructor <;> norm_num

end WikiPhysics.CaesiumStandard
