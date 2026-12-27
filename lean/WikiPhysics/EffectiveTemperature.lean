import WikiPhysics.Basic

/-!
# Effective temperature (טמפרטורה אפקטיבית)

Checks of the derivations and worked examples of the article.

* **Sun**: from the IAU 2015 nominal luminosity `L = 3.828e26 W` and radius `R = 6.957e8 m`,
  `T_eff = (L / (4π R² σ))^{1/4}` (written as `√√`) lies inside the measured value
  `5772.0 ± 0.8 K` (axiom; published bar, Prša et al. 2016).
* **Solar constant**: `S = L / (4π d²)` with `d = 1 au` lies inside the measured total solar
  irradiance `1360.8 ± 0.5 W/m²` (axiom; published bar of Kopp & Lean 2011, quoted from memory).
* **Planetary balance**: `π r² (1−a) S = 4π r² σ T⁴` gives `T⁴ = (1−a) S / (4σ)` (algebra);
  Earth with `a = 0.306`, `S = 1361`: `T_eff ∈ (253.5, 254.5) K`; the effective emissivity
  `(254/288)⁴ ∈ (0.60, 0.61)`; the surface flux `σ · 288⁴ ≈ 390 W/m²`.
* **Eddington grey atmosphere**: `T⁴ = (3/4) T_eff⁴ (τ + 2/3)` equals `T_eff⁴` exactly at `τ = 2/3`,
  and is `T_eff⁴ / 2` at the surface; the moment constant `K(0) = J(0)/3 = F/(6π)`.
* **Emissivity example**, **star radius example** `100 · (5772/3500)² ≈ 272`, **Wien peak** 502 nm,
  **Jupiter** internal-heat ratio `(124/110)⁴ ∈ (1.6, 1.7)`.
* **Two-bath oscillator**: the sum of two independent white noises of strengths `2γᵢ k_B Tᵢ` equals
  the noise of one bath with `γ₁ + γ₂` at `T_eff = (γ₁T₁ + γ₂T₂)/(γ₁ + γ₂)`; numbers give 150 K.

`σ` is used in its rounded CODATA form `5.670374419e-8` (the exact value follows from the SI
constants; the rounding error, 1e-10 relative, is far below every margin here).
Not checked: the spectral-class temperature ranges (approximate, quoted) and the albedos of Mars,
Jupiter and the Moon (approximate values from the literature).
-/

namespace WikiPhysics.EffectiveTemperature

open Real

noncomputable section

def sigma : ℝ := 5.670374419e-8

/-! ## The Sun -/

def Lsun : ℝ := 3.828e26
def Rsun : ℝ := 6.957e8
def au : ℝ := 1.495978707e11

/-- `T_eff⁴ = L / (4π R² σ)` -/
def Teff4 : ℝ := Lsun / (4 * π * Rsun ^ 2 * sigma)
def Teff : ℝ := Real.sqrt (Real.sqrt Teff4)

axiom Teff_meas : ℝ
/-- measured solar effective temperature, K (published bar) -/
axiom Teff_meas_bar : (pm 5772.0 0.8).mem Teff_meas

theorem Teff4_bounds : ((5771.2 : ℝ) ^ 2) ^ 2 < Teff4 ∧ Teff4 < ((5772.8 : ℝ) ^ 2) ^ 2 := by
  have hp1 := Real.pi_gt_d4; have hp2 := Real.pi_lt_d4
  unfold Teff4 Lsun Rsun sigma
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

theorem sun_within_error_bar : (pm 5772.0 0.8).mem Teff := by
  obtain ⟨h1, h2⟩ := Teff4_bounds
  have l1 : Real.sqrt (((5771.2 : ℝ) ^ 2) ^ 2) < Real.sqrt Teff4 := Real.sqrt_lt_sqrt (by positivity) h1
  have u1 : Real.sqrt Teff4 < Real.sqrt (((5772.8 : ℝ) ^ 2) ^ 2) :=
    Real.sqrt_lt_sqrt (by linarith [sq_nonneg ((5771.2 : ℝ) ^ 2)]) h2
  rw [Real.sqrt_sq (by positivity)] at l1 u1
  have l2 : Real.sqrt ((5771.2 : ℝ) ^ 2) < Real.sqrt (Real.sqrt Teff4) :=
    Real.sqrt_lt_sqrt (by positivity) l1
  have u2 : Real.sqrt (Real.sqrt Teff4) < Real.sqrt ((5772.8 : ℝ) ^ 2) :=
    Real.sqrt_lt_sqrt (Real.sqrt_nonneg _) u1
  rw [Real.sqrt_sq (by norm_num)] at l2 u2
  show (5772.0 : ℝ) - 0.8 ≤ Teff ∧ Teff ≤ 5772.0 + 0.8
  unfold Teff
  constructor <;> linarith

/-! ## Solar constant -/

def S : ℝ := Lsun / (4 * π * au ^ 2)

axiom S_meas : ℝ
/-- total solar irradiance, W/m² (published bar, Kopp & Lean 2011) -/
axiom S_meas_bar : (pm 1360.8 0.5).mem S_meas

theorem solarConstant_within_error_bar : (pm 1360.8 0.5).mem S := by
  have hp1 := Real.pi_gt_d4; have hp2 := Real.pi_lt_d4
  show (1360.8 : ℝ) - 0.5 ≤ S ∧ S ≤ 1360.8 + 0.5
  unfold S Lsun au
  constructor
  · rw [le_div_iff₀ (by positivity)]; nlinarith
  · rw [div_le_iff₀ (by positivity)]; nlinarith

/-! ## Planets -/

/-- energy balance: absorbed over the cross-section, emitted over the whole sphere -/
theorem balance (r a S0 T : ℝ) (hr : r ≠ 0) (hs : sigma ≠ 0)
    (h : π * r ^ 2 * (1 - a) * S0 = 4 * π * r ^ 2 * sigma * T ^ 4) :
    T ^ 4 = (1 - a) * S0 / (4 * sigma) := by
  have key : π * r ^ 2 * ((1 - a) * S0 - T ^ 4 * (4 * sigma)) = 0 := by linear_combination h
  rcases mul_eq_zero.mp key with h0 | h0
  · exfalso
    have : 0 < π * r ^ 2 := mul_pos Real.pi_pos (by positivity)
    linarith
  · rw [eq_div_iff (mul_ne_zero (by norm_num) hs)]
    linarith

theorem earth_absorbed : (1 - 0.306 : ℝ) * 1361 / 4 = 236.1335 := by norm_num

theorem earth_Teff4 : (253.5 : ℝ) ^ 4 < (1 - 0.306) * 1361 / (4 * sigma) ∧
    (1 - 0.306) * 1361 / (4 * sigma) < (254.5 : ℝ) ^ 4 := by
  unfold sigma; constructor <;> norm_num

theorem earth_emissivity : 0.60 < ((254 : ℝ) / 288) ^ 4 ∧ ((254 : ℝ) / 288) ^ 4 < 0.61 := by
  constructor <;> norm_num

theorem surface_flux : 389 < sigma * 288 ^ 4 ∧ sigma * 288 ^ 4 < 391 := by
  unfold sigma; constructor <;> norm_num

theorem subsolar_factor : Real.sqrt (Real.sqrt 4) = Real.sqrt 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem jupiter_internal : 1.6 < ((124 : ℝ) / 110) ^ 4 ∧ ((124 : ℝ) / 110) ^ 4 < 1.7 := by
  constructor <;> norm_num

/-! ## Grey atmosphere (Eddington) -/

def eddT4 (Te4 τ : ℝ) : ℝ := 3 / 4 * Te4 * (τ + 2 / 3)

theorem edd_at_two_thirds (Te4 : ℝ) : eddT4 Te4 (2 / 3) = Te4 := by unfold eddT4; ring

theorem edd_surface (Te4 : ℝ) : eddT4 Te4 0 = Te4 / 2 := by unfold eddT4; ring

/-- `K(0) = J(0)/3` with `J(0) = F/(2π)` -/
theorem edd_K0 (F : ℝ) : F / (2 * π) / 3 = F / (6 * π) := by
  have := Real.pi_pos.ne'
  first | ring | (field_simp; ring) | field_simp

/-- `J = 3K = (3F/4π)(τ + 2/3)` from `K = Fτ/(4π) + F/(6π)` -/
theorem edd_J (F τ : ℝ) : 3 * (F / (4 * π) * τ + F / (6 * π)) = 3 * F / (4 * π) * (τ + 2 / 3) := by
  have := Real.pi_pos.ne'
  first | ring | (field_simp; ring) | field_simp

/-! ## Other worked numbers -/

theorem emissivity_example : 0.9 * sigma * 300 ^ 4 < 414 ∧ 413 < 0.9 * sigma * 300 ^ 4 := by
  unfold sigma; constructor <;> norm_num

theorem star_radius : 271 < 100 * ((5772 : ℝ) / 3500) ^ 2 ∧ 100 * ((5772 : ℝ) / 3500) ^ 2 < 273 := by
  constructor <;> norm_num

theorem wien_peak : 5.02e-7 < (2.897771955e-3 : ℝ) / 5772 ∧ (2.897771955e-3 : ℝ) / 5772 < 5.03e-7 := by
  constructor <;> norm_num

/-! ## Two baths -/

theorem two_bath_noise (g1 g2 T1 T2 k : ℝ) (hg : g1 + g2 ≠ 0) :
    2 * g1 * k * T1 + 2 * g2 * k * T2 = 2 * (g1 + g2) * k * ((g1 * T1 + g2 * T2) / (g1 + g2)) := by
  first | (field_simp; ring) | field_simp

theorem two_bath_example : ((1 : ℝ) * 300 + 3 * 100) / (1 + 3) = 150 := by norm_num

end

end WikiPhysics.EffectiveTemperature
