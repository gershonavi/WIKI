import WikiPhysics.Basic

/-!
# Metamaterial cloaking (הלטה במטא-חומרים)

* Pendry's spherical cloak: r' = R₁ + r(R₂ − R₁)/R₂ squeezes the ball r < R₂ into the shell
  R₁ < r' < R₂. With ε' = ΛΛᵀ/det Λ for a radial map,
  ε'_r = f'·r²/r'² = (R₂/(R₂ − R₁))·((r' − R₁)/r')², ε'_θ = ε'_φ = 1/f' = R₂/(R₂ − R₁).
* Cylindrical cloak: ε_r·ε_θ = ((r − a)/r)·(r/(r − a)) = 1.
* 2006 microwave cloak (a = 27.1 mm, b = 58.9 mm): ε_z = (b/(b − a))² ≈ 3.43;
  free-space wavelength at 8.5 GHz ≈ 3.53 cm.
* The grazing ray must go round the hidden core: 2(b − a) + πa > 2b. A cloak in vacuum
  that is lossless and dispersionless (v_phase = v_group ≤ c) cannot do this in the
  free-space time 2b/c — such a broadband cloak is excluded.
* Carpet cloak (Liu et al. 2009): operation from 13 to 16 GHz, a fractional bandwidth > 20 %.
-/

namespace WikiPhysics.MetamaterialCloaking

open Real

/-! ## Spherical cloak -/

noncomputable def f (R₁ R₂ r : ℝ) : ℝ := R₁ + r * (R₂ - R₁) / R₂

theorem f_zero (R₁ R₂ : ℝ) : f R₁ R₂ 0 = R₁ := by unfold f; ring

theorem f_outer (R₁ R₂ : ℝ) (h : R₂ ≠ 0) : f R₁ R₂ R₂ = R₂ := by
  unfold f; field_simp; ring

/-- Inverse map r = (r' − R₁)R₂/(R₂ − R₁). -/
theorem f_inverse (R₁ R₂ r' : ℝ) (h : R₂ - R₁ ≠ 0) (h2 : R₂ ≠ 0) :
    f R₁ R₂ ((r' - R₁) * R₂ / (R₂ - R₁)) = r' := by
  unfold f; field_simp; ring

/-- Radial permittivity of the cloak. -/
theorem eps_radial (R₁ R₂ r' : ℝ) (h : R₂ - R₁ ≠ 0) (h2 : R₂ ≠ 0) (hr : r' ≠ 0) :
    (R₂ - R₁) / R₂ * ((r' - R₁) * R₂ / (R₂ - R₁)) ^ 2 / r' ^ 2
      = R₂ / (R₂ - R₁) * ((r' - R₁) / r') ^ 2 := by
  field_simp; ring

/-- Tangential components: 1/f' = R₂/(R₂ − R₁). -/
theorem eps_tangential (R₁ R₂ : ℝ) (h : R₂ - R₁ ≠ 0) (h2 : R₂ ≠ 0) :
    1 / ((R₂ - R₁) / R₂) = R₂ / (R₂ - R₁) := by
  field_simp

/-- At the inner surface the radial permittivity vanishes. -/
theorem eps_radial_inner (R₁ R₂ : ℝ) : R₂ / (R₂ - R₁) * ((R₁ - R₁) / R₁) ^ 2 = 0 := by
  simp

/-! ## Cylindrical cloak -/

theorem cyl_product (r a : ℝ) (hr : r ≠ 0) (hra : r - a ≠ 0) :
    (r - a) / r * (r / (r - a)) = 1 := by
  field_simp

theorem schurig_eps_z : 3.43 < ((58.9 : ℝ) / (58.9 - 27.1)) ^ 2 ∧
    ((58.9 : ℝ) / (58.9 - 27.1)) ^ 2 < 3.44 := by
  constructor <;> norm_num

theorem wavelength_8p5GHz : 0.0352 < c / 8.5e9 ∧ c / 8.5e9 < 0.0353 := by
  unfold c; constructor <;> norm_num

/-! ## Why a perfect broadband cloak is impossible -/

/-- The ray aimed at the centre must detour round the core of radius a. -/
theorem detour_longer (a b : ℝ) (ha : 0 < a) : 2 * b < 2 * (b - a) + π * a := by
  have := Real.pi_gt_three
  nlinarith

/-- No dispersion (v_p = v_g), causality (v_g ≤ c), the detour L > cT done in time T: impossible. -/
theorem dispersionless_cloak_excluded (vp vg cc T L : ℝ) (hT : 0 < T)
    (hdisp : vp = vg) (hcaus : vg ≤ cc) (hpath : cc * T < L) (htime : vp * T = L) : False := by
  subst hdisp
  nlinarith

/-! ## Carpet cloak -/

/-- Frequency band (GHz) over which the 2009 ground-plane cloak was demonstrated. -/
axiom band_lo : ℝ
axiom band_hi : ℝ
axiom band_lo_val : band_lo = 13
axiom band_hi_val : band_hi = 16

theorem fractional_bandwidth : 0.2 < (band_hi - band_lo) / ((band_hi + band_lo) / 2) := by
  rw [band_lo_val, band_hi_val]; norm_num

end WikiPhysics.MetamaterialCloaking
