import WikiPhysics.Basic

/-!
# Irradiance

Checks for the Hebrew article "הקרנה (רדיומטריה)":

* inverse-square law: `E(2r) = E(r)/4`, and moving to `r/√2` doubles the irradiance;
* Alpha Centauri A (1.5 L☉, 4.34 ly) gives 2.6–2.8 × 10⁻⁸ W/m² at the Earth;
* a plane wave carrying the solar constant (1361 W/m²) has field amplitude
  `E_m = √(2 Z₀ E_e)` of 1012–1013.5 V/m (Z₀ = 376.730 Ω);
* Stefan–Boltzmann: `σT⁴(R☉/au)²` with the IAU nominal T = 5772 K and R☉ = 6.957 × 10⁸ m gives 1361.2 W/m²,
  inside the measured total solar irradiance 1360.8 ± 0.5 W/m² (Kopp & Lean 2011);
* for a tilted surface the reflected component is `ρ E_glob (1 − cos β)/2`: zero for a horizontal panel,
  and only `ρ/2` of the global irradiance even for a vertical one.
-/

namespace WikiPhysics.IrradianceRadiometry

noncomputable def pointIrr (P r : ℝ) : ℝ := P / (4 * Real.pi * r ^ 2)

theorem double_distance (P r : ℝ) (hr : r ≠ 0) : pointIrr P (2 * r) = pointIrr P r / 4 := by
  have := Real.pi_pos.ne'
  unfold pointIrr; field_simp <;> ring

theorem double_irradiance (P r : ℝ) (hr : r ≠ 0) :
    pointIrr P (r / Real.sqrt 2) = 2 * pointIrr P r := by
  have := Real.pi_pos.ne'
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  unfold pointIrr; rw [div_pow, h2]; field_simp <;> ring

theorem alpha_cen :
    2.6e-8 < pointIrr (1.5 * 3.828e26) (4.34 * 9.4607e15) ∧
      pointIrr (1.5 * 3.828e26) (4.34 * 9.4607e15) < 2.8e-8 := by
  have h1 := Real.pi_gt_d2
  have h2 := Real.pi_lt_d2
  unfold pointIrr
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

theorem solar_field :
    1012 < Real.sqrt (2 * 376.730 * 1361) ∧ Real.sqrt (2 * 376.730 * 1361) < 1013.5 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- Stefan–Boltzmann constant, W m⁻² K⁻⁴ (from the exact SI constants, 10 digits). -/
def sigma : ℝ := 5.670374419e-8

noncomputable def tsiModel : ℝ := sigma * 5772 ^ 4 * (6.957e8 / 1.495978707e11) ^ 2

/-- Total solar irradiance, Kopp & Lean (2011). -/
axiom tsi : ℝ
axiom tsi_bar : (pm 1360.8 0.5).mem tsi

theorem tsi_within_error_bar : (pm 1360.8 0.5).mem tsiModel := by
  simp only [pm, Bar.mem, tsiModel, sigma]; constructor <;> norm_num

/-- Ground-reflected irradiance on a plane tilted by β: `ρ E (1 − cos β)/2`. -/
noncomputable def reflected (ρ Eg β : ℝ) : ℝ := ρ * Eg * (1 - Real.cos β) / 2

theorem reflected_horizontal (ρ Eg : ℝ) : reflected ρ Eg 0 = 0 := by
  simp [reflected]

theorem reflected_vertical (ρ Eg : ℝ) : reflected ρ Eg (Real.pi / 2) = ρ / 2 * Eg := by
  simp [reflected, Real.cos_pi_div_two]; ring

end WikiPhysics.IrradianceRadiometry
