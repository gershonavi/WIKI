import WikiPhysics.Basic

/-!
# Planck (spacecraft) — פלאנק (לוויין)

Checks of the worked numbers in the article.

* `nu_peak_cmb`: the peak of the CMB blackbody in frequency units, `ν = x_p k T / h` with
  `x_p = 2.821439` and `T = 2.7255 K`, is 160.2–160.3 GHz. `nu_sz_null`: the null of the thermal
  Sunyaev–Zel'dovich distortion, `x₀ = 3.830`, falls at 217.4–217.6 GHz. The roots `x_p`, `x₀` of
  `3(1 − e^{−x}) = x` and `x coth(x/2) = 4` are **inputs** (not proved here; exp is avoided).
* `wavelength_143`: λ = c/ν at 143 GHz is 2.096–2.097 mm; `diffraction_143_arcmin`: the diffraction
  estimate `1.22 λ/D` with D = 1.5 m is 5.8–5.9 arcmin (the measured beam is ≈ 7.1′; the estimate is
  only a lower bound for an edge-tapered dish, not a prediction of the beam).
* `l2_distance`: any positive `r` with `r³ = a³ μ/3` (Hill approximation for the Sun–Earth L2 point,
  `a = 1.496e11 m`, `μ = 3.040e-6` for Earth + Moon) lies between 1.49 and 1.51 million km.
* `acoustic_multipole`: `ℓ_A = π/θ*` with `100 θ* = 1.04110` is 301.7–301.8.
* `omega_m_value`: `Ω_m = (ω_b + ω_c + ω_ν)/h²` with the Planck 2018 central values
  `ω_b = 0.02237`, `ω_c = 0.1200`, `ω_ν = 0.000645` (Σm_ν = 0.06 eV) and `h = 0.6736` is
  0.3151–0.3153. **Experimental axiom** `planck_Omega_m` with the published bar 0.3153 ± 0.0073
  (Planck 2018 VI, TT,TE,EE+lowE+lensing; quoted from memory). `omega_m_within_error_bar`:
  this is a consistency check of the published parameter set, not an independent prediction.
  `omega_lambda_flat`: flatness gives Ω_Λ = 1 − Ω_m − Ω_r in 0.6846–0.6849 (Ω_r = 9.0e-5).
* `mpc_per_kms_in_gyr`: 1 Mpc/(km/s) is 977.7–977.9 Gyr (Julian year); `hubble_time`: 1/H₀ for
  H₀ = 67.36 km/s/Mpc is 14.51–14.52 Gyr.
* **Experimental axioms** `planck_H0` (67.36 ± 0.54, Planck 2018) and `shoes_H0` (73.04 ± 1.04,
  Riess et al. 2022), both published bars quoted from memory. `hubble_tension_sigma`: for the central
  values the difference is between 4.8 and 4.9 standard deviations (errors added in quadrature,
  assuming Gaussian independent errors). `hubble_bars_disjoint`: the two 1σ bars do not overlap.
-/

namespace WikiPhysics.PlanckSpacecraft

noncomputable section

open WikiPhysics

/-- CMB temperature (K), FIRAS value used as an input. -/
def T0 : ℝ := 2.7255

/-- Root of 3(1 − e^{−x}) = x (peak of B_ν), used as an input. -/
def xPeak : ℝ := 2.821439
/-- Root of x coth(x/2) = 4 (thermal SZ null), used as an input. -/
def xSZ : ℝ := 3.830

def nuOf (x : ℝ) : ℝ := x * kB * T0 / h

theorem nu_peak_cmb : (160.2e9 : ℝ) < nuOf xPeak ∧ nuOf xPeak < 160.3e9 := by
  unfold nuOf xPeak T0 kB h; constructor <;> norm_num

theorem nu_sz_null : (217.4e9 : ℝ) < nuOf xSZ ∧ nuOf xSZ < 217.6e9 := by
  unfold nuOf xSZ T0 kB h; constructor <;> norm_num

def lam143 : ℝ := c / 143e9

theorem wavelength_143 : (2.096e-3 : ℝ) < lam143 ∧ lam143 < 2.097e-3 := by
  unfold lam143 c; constructor <;> norm_num

/-- Diffraction estimate 1.22 λ/D in arcminutes, D = 1.5 m. -/
def diff143 : ℝ := 1.22 * lam143 / 1.5 * (10800 / Real.pi)

theorem diffraction_143_arcmin : (5.8 : ℝ) < diff143 ∧ diff143 < 5.9 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have hp : 0 < Real.pi := Real.pi_pos
  unfold diff143 lam143 c
  have e : (1.22 : ℝ) * ((299792458 : ℝ) / 143e9) / 1.5 * (10800 / Real.pi)
      = (1.22 * ((299792458 : ℝ) / 143e9) / 1.5 * 10800) / Real.pi := by
    rw [mul_div_assoc']
  rw [e]
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

def aEarth : ℝ := 1.496e11
def muEM : ℝ := 3.040e-6

theorem l2_distance (r : ℝ) (hr : 0 < r) (hcube : r ^ 3 = aEarth ^ 3 * muEM / 3) :
    (1.49e9 : ℝ) < r ∧ r < 1.51e9 := by
  have lo : (1.49e9 : ℝ) ^ 3 < r ^ 3 := by rw [hcube]; unfold aEarth muEM; norm_num
  have hi : r ^ 3 < (1.51e9 : ℝ) ^ 3 := by rw [hcube]; unfold aEarth muEM; norm_num
  constructor
  · exact lt_of_pow_lt_pow_left₀ 3 hr.le lo
  · exact lt_of_pow_lt_pow_left₀ 3 (by norm_num) hi

def thetaStar : ℝ := 1.04110e-2

theorem acoustic_multipole :
    (301.7 : ℝ) < Real.pi / thetaStar ∧ Real.pi / thetaStar < 301.8 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  unfold thetaStar
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith

def omb : ℝ := 0.02237
def omc : ℝ := 0.1200
def omnu : ℝ := 0.000645
def hh : ℝ := 0.6736

def OmegaM : ℝ := (omb + omc + omnu) / hh ^ 2

theorem omega_m_value : (0.3151 : ℝ) < OmegaM ∧ OmegaM < 0.3153 := by
  unfold OmegaM omb omc omnu hh; constructor <;> norm_num

/-- Planck 2018 (TT,TE,EE+lowE+lensing): Ω_m = 0.3153 ± 0.0073 (published bar, from memory). -/
axiom planck_Omega_m : ℝ
axiom planck_Omega_m_bar : (pm 0.3153 0.0073).mem planck_Omega_m

theorem omega_m_within_error_bar : (pm 0.3153 0.0073).mem OmegaM := by
  have h := omega_m_value
  unfold pm Bar.mem
  constructor <;> linarith [h.1, h.2]

def OmegaR : ℝ := 9.0e-5

theorem omega_lambda_flat :
    (0.6846 : ℝ) < 1 - OmegaM - OmegaR ∧ 1 - OmegaM - OmegaR < 0.6849 := by
  unfold OmegaM OmegaR omb omc omnu hh; constructor <;> norm_num

/-- 1 Mpc/(km/s) in Gyr: (3.085677581e19 km)/(km/s) / (3.15576e16 s/Gyr). -/
def mpcPerKmsGyr : ℝ := 3.085677581e19 / 3.15576e16

theorem mpc_per_kms_in_gyr : (977.7 : ℝ) < mpcPerKmsGyr ∧ mpcPerKmsGyr < 977.9 := by
  unfold mpcPerKmsGyr; constructor <;> norm_num

theorem hubble_time :
    (14.51 : ℝ) < mpcPerKmsGyr / 67.36 ∧ mpcPerKmsGyr / 67.36 < 14.52 := by
  unfold mpcPerKmsGyr; constructor <;> norm_num

/-- Planck 2018: H₀ = 67.36 ± 0.54 km/s/Mpc (published bar, from memory). -/
axiom planck_H0 : ℝ
axiom planck_H0_bar : (pm 67.36 0.54).mem planck_H0
/-- SH0ES (Riess et al. 2022): H₀ = 73.04 ± 1.04 km/s/Mpc (published bar, from memory). -/
axiom shoes_H0 : ℝ
axiom shoes_H0_bar : (pm 73.04 1.04).mem shoes_H0

/-- Central-value tension in units of the quadrature-combined σ: between 4.8 and 4.9. -/
theorem hubble_tension_sigma :
    (4.8 : ℝ) ^ 2 < (73.04 - 67.36) ^ 2 / (1.04 ^ 2 + 0.54 ^ 2) ∧
    (73.04 - 67.36 : ℝ) ^ 2 / (1.04 ^ 2 + 0.54 ^ 2) < 4.9 ^ 2 := by
  constructor <;> norm_num

/-- The two 1σ intervals are disjoint: every value allowed by Planck is below every SH0ES value. -/
theorem hubble_bars_disjoint : planck_H0 < shoes_H0 := by
  have a := planck_H0_bar
  have b := shoes_H0_bar
  unfold pm Bar.mem at a b
  linarith [a.2, b.1]

end

end WikiPhysics.PlanckSpacecraft
