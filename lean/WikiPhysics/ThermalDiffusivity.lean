import WikiPhysics.Basic

/-!
# Thermal diffusivity (דיפוזיביות תרמית)

Checks of the derivations and worked examples of the article.

* `α = k/(ρ c_p)` for copper (≈ 116 mm²/s), water (≈ 0.145 mm²/s) and air at 300 K (≈ 22 mm²/s).
* **Experimental axiom**: the tabulated thermal diffusivity of water at 25 °C, `0.143 mm²/s`, with a
  bar of ±0.004 mm²/s that is **ours** (it covers the spread between handbooks). The theorem
  `water_within_error_bar` proves that `k/(ρ c_p)` with handbook values `k = 0.6065`, `ρ = 997.05`,
  `c_p = 4181.3` (quoted from memory, SI units) falls inside it. This is a consistency check between
  measured quantities, not a first-principles prediction.
* **Fundamental solution**: with `∂_t G = G(−1/(2t) + x²/(4αt²))` and
  `∂_x² G = G(−1/(2αt) + x²/(4α²t²))`, the heat equation `∂_t G = α ∂_x² G` holds (algebra; the
  derivative formulas are those of the article).
* **Periodic wave**: `((1+i)/d)² = 2i/d²`, which equals `iω/α` when `d² = 2α/ω`; the daily damping
  depth in soil `d² = 10⁻⁶ · 86400/(2π)` gives `d ∈ (0.117, 0.118) m`; the annual phase lag at 1 m
  is about 26 days.
* **Diffusion times** for 1 cm, the steel example (`√(αt)`, temperature 141 °C with erf(0.365) = 0.394
  taken from tables), Parker's constant `1.37/π² ∈ (0.1388, 0.1389)`, the flash example (5.0 ms),
  the thermal-confinement time in tissue (180 μs), contact temperatures via effusivities, and the
  Prandtl numbers of air and water.
Not checked: the value 1.37 itself (half rise of the Fourier series) and erf(0.365); the soil
diffusivity 0.5 mm²/s is a typical value, not a measurement.
-/

namespace WikiPhysics.ThermalDiffusivity

open Real

noncomputable section

/-! ## Definition and three materials -/

def alpha (k rho cp : ℝ) : ℝ := k / (rho * cp)

theorem copper : 1.16e-4 < alpha 401 8960 385 ∧ alpha 401 8960 385 < 1.17e-4 := by
  unfold alpha; constructor <;> norm_num

theorem air : 2.2e-5 < alpha 0.0263 1.177 1007 ∧ alpha 0.0263 1.177 1007 < 2.23e-5 := by
  unfold alpha; constructor <;> norm_num

def waterTheory : ℝ := alpha 0.6065 997.05 4181.3 * 1e6

axiom water_meas : ℝ
/-- tabulated diffusivity of water at 25 °C, mm²/s; the ±0.004 bar is ours -/
axiom water_meas_bar : (pm 0.143 0.004).mem water_meas

theorem water_within_error_bar : (pm 0.143 0.004).mem waterTheory := by
  show (0.143 : ℝ) - 0.004 ≤ waterTheory ∧ waterTheory ≤ 0.143 + 0.004
  unfold waterTheory alpha; constructor <;> norm_num

theorem copper_water_ratio : 790 < (1.16e-4 : ℝ) / 1.45e-7 ∧ (1.16e-4 : ℝ) / 1.45e-7 < 810 := by
  constructor <;> norm_num

/-! ## Heat equation solutions -/

/-- the Gaussian kernel satisfies `∂_t G = α ∂_x² G` -/
theorem gaussian_heat (G x t a : ℝ) (ht : t ≠ 0) (ha : a ≠ 0) :
    G * (-1 / (2 * t) + x ^ 2 / (4 * a * t ^ 2))
      = a * ((-1 / (2 * a * t) + x ^ 2 / (4 * a ^ 2 * t ^ 2)) * G) := by
  first | (field_simp; ring) | field_simp

/-- `(1 + i)² = 2i`, so `κ = (1+i)/d` has `κ² = 2i/d²` -/
theorem kappa_sq (d : ℝ) (hd : d ≠ 0) :
    ((1 + Complex.I) / (d : ℂ)) ^ 2 = 2 * Complex.I / (d : ℂ) ^ 2 := by
  rw [div_pow]; congr 1; rw [add_sq, Complex.I_sq]; ring

/-- with `d² = 2α/ω`, `2/d² = ω/α` -/
theorem damping_depth (a w d : ℝ) (ha : a ≠ 0) (hw : w ≠ 0) (hd : d ^ 2 = 2 * a / w) :
    2 / d ^ 2 = w / a := by
  rw [hd]; field_simp

/-- daily damping depth in soil: `d² = 2 · 0.5e-6 / (2π/86400)` -/
theorem soil_daily : (0.117 : ℝ) ^ 2 < 1e-6 * 86400 / (2 * π) ∧ 1e-6 * 86400 / (2 * π) < (0.118 : ℝ) ^ 2 := by
  have hp1 := Real.pi_gt_d4; have hp2 := Real.pi_lt_d4
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

theorem sqrt365 : (19.1 : ℝ) ^ 2 < 365 ∧ (365 : ℝ) < 19.11 ^ 2 := by constructor <;> norm_num

theorem annual_lag : 25.8 < (0.446 : ℝ) / (2 * π) * 365 ∧ (0.446 : ℝ) / (2 * π) * 365 < 26 := by
  have hp1 := Real.pi_gt_d4; have hp2 := Real.pi_lt_d4
  rw [div_mul_eq_mul_div]
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

/-! ## Diffusion times and examples -/

theorem time_copper : (1e-4 : ℝ) / 1.11e-4 < 0.91 := by norm_num
theorem time_water : 699 < (1e-4 : ℝ) / 1.43e-7 ∧ (1e-4 : ℝ) / 1.43e-7 < 700 := by
  constructor <;> norm_num
theorem time_brick : 192 < (1e-4 : ℝ) / 5.2e-7 ∧ (1e-4 : ℝ) / 5.2e-7 < 193 := by
  constructor <;> norm_num

theorem steel_length : 0.01371 < Real.sqrt (1.88e-5 * 10) ∧ Real.sqrt (1.88e-5 * 10) < 0.01372 := by
  have l := Real.sqrt_lt_sqrt (by positivity) (show (0.01371 : ℝ) ^ 2 < 1.88e-5 * 10 by norm_num)
  have u := Real.sqrt_lt_sqrt (by positivity) (show (1.88e-5 * 10 : ℝ) < 0.01372 ^ 2 by norm_num)
  rw [Real.sqrt_sq (by norm_num)] at l u
  exact ⟨l, u⟩

theorem steel_eta : 0.364 < (0.01 : ℝ) / (2 * 0.013711) ∧ (0.01 : ℝ) / (2 * 0.013711) < 0.366 := by
  constructor <;> norm_num

theorem steel_temperature : (220 : ℝ) + (20 - 220) * 0.394 = 141.2 := by norm_num

theorem parker_constant : 0.1388 < (1.37 : ℝ) / π ^ 2 ∧ (1.37 : ℝ) / π ^ 2 < 0.1389 := by
  have hp1 := Real.pi_gt_d4; have hp2 := Real.pi_lt_d4
  have s1 : (3.1415 : ℝ) ^ 2 < π ^ 2 := by nlinarith
  have s2 : π ^ 2 < (3.1416 : ℝ) ^ 2 := by nlinarith
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

theorem flash_copper : 4.99e-3 < (0.1388 : ℝ) * (2e-3) ^ 2 / 1.11e-4 ∧
    (0.1388 : ℝ) * (2e-3) ^ 2 / 1.11e-4 < 5.01e-3 := by
  constructor <;> norm_num

theorem tissue_confinement : (1e-5 : ℝ) ^ 2 / (4 * 1.4e-7) = 1.25e-4 / 0.7 ∧
    (1.25e-4 : ℝ) / 0.7 < 1.8e-4 := by
  constructor <;> norm_num

/-! ## Effusivity and contact temperature -/

theorem effusivity_skin : 1583 < Real.sqrt (0.6 * 1000 * 4180) ∧ Real.sqrt (0.6 * 1000 * 4180) < 1585 := by
  have l := Real.sqrt_lt_sqrt (by positivity) (show (1583 : ℝ) ^ 2 < 0.6 * 1000 * 4180 by norm_num)
  have u := Real.sqrt_lt_sqrt (by positivity) (show (0.6 * 1000 * 4180 : ℝ) < 1585 ^ 2 by norm_num)
  rw [Real.sqrt_sq (by norm_num)] at l u
  exact ⟨l, u⟩

theorem contact_steel : 21.2 < ((1584 : ℝ) * 33 + 14740 * 20) / (1584 + 14740) ∧
    ((1584 : ℝ) * 33 + 14740 * 20) / (1584 + 14740) < 21.3 := by
  constructor <;> norm_num

theorem contact_pine : 30.0 < ((1584 : ℝ) * 33 + 464 * 20) / (1584 + 464) ∧
    ((1584 : ℝ) * 33 + 464 * 20) / (1584 + 464) < 30.1 := by
  constructor <;> norm_num

theorem prandtl : 0.71 < (1.57e-5 : ℝ) / 2.2e-5 ∧ (1.57e-5 : ℝ) / 2.2e-5 < 0.72 ∧
    6.2 < (8.9e-7 : ℝ) / 1.43e-7 ∧ (8.9e-7 : ℝ) / 1.43e-7 < 6.3 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

end

end WikiPhysics.ThermalDiffusivity
