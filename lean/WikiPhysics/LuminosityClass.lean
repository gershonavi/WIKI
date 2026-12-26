import WikiPhysics.Basic

/-!
# Luminosity class (מחלקת בהירות)

What is checked here:
* `sun_gravity`: `g = GM/R²` with the IAU nominal `GM_☉ = 1.3271244 × 10²⁰ m³ s⁻²` and
  `R_☉ = 6.957 × 10⁸ m`: `g ∈ (274.1, 274.3)` m s⁻² (log g ≈ 4.44 in cgs).
* `sun_luminosity`: `L = 4πR²σT⁴` with T = 5772 K and σ = 5.670374419 × 10⁻⁸ W m⁻² K⁻⁴
  (taken as a given number): `L ∈ (3.827, 3.829) × 10²⁶ W` (nominal 3.828 × 10²⁶ W).
* `giant_luminosity_ratio`: a difference of 4.1 mag is a luminosity ratio `10^{1.64}`; the number
  43.65 used in the article satisfies `43.6²⁵ < 10⁴¹ < 43.7²⁵`, i.e. `10^{1.64} ∈ (43.6, 43.7)`.
* `giant_gravity_ratio`: for M = 2 M_☉ and `R²/R_☉² = 43.65`, `g/g_☉ = 2/43.65 ∈ (0.0458, 0.0459)`.
* `spectroscopic_parallax_dwarf`: m = 9.83 and M = 4.83 give `log d = (m − M + 5)/5 = 2`, d = 100 pc.
* `spectroscopic_parallax_giant`: with M = +0.83, `log d = 2.8`; the distance `d = 10^{2.8}`
  satisfies `630⁵ < 10¹⁴ < 631⁵`, so d ∈ (630, 631) pc.
* `magnitude_error_factor`: an error of 0.5 mag in M changes d by `10^{0.1} ∈ (1.2589, 1.2590)`;
  `extinction_factor`: ignoring 1 mag of extinction overestimates d by `10^{0.2} ∈ (1.584, 1.585)`.
* `alpha_cen_spec_distance`: for α Cen A (G2 V), m_V ≈ −0.01 (quoted from memory) and the solar
  calibration M_V = 4.83 give `log d = 0.032`, i.e. `d¹²⁵ = 10⁴`, hence d < 1.08 pc.
* Experimental axiom: the trigonometric parallax of α Cen, 747.17 ± 0.61 mas (Kervella et al.
  2016; published bar, quoted from memory). `spectroscopic_parallax_outside_error_bar`: the
  spectroscopic distance (< 1.08 pc) is excluded by the measured distance (> 1.337 pc): a
  single-star spectroscopic parallax errs here by about 20 %.

Not checked: the calibration of absolute magnitudes for each MK class (empirical, approximate).
-/

namespace WikiPhysics.LuminosityClass

open WikiPhysics

theorem sun_gravity : (274.1 : ℝ) < 1.3271244e20 / (6.957e8) ^ 2 ∧
    1.3271244e20 / (6.957e8 : ℝ) ^ 2 < 274.3 := by
  constructor <;> norm_num

theorem sun_luminosity :
    (3.827e26 : ℝ) < 4 * Real.pi * (6.957e8) ^ 2 * 5.670374419e-8 * 5772 ^ 4 ∧
      4 * Real.pi * (6.957e8 : ℝ) ^ 2 * 5.670374419e-8 * 5772 ^ 4 < 3.829e26 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  constructor <;> nlinarith

theorem giant_luminosity_ratio : (43.6 : ℝ) ^ 25 < 10 ^ 41 ∧ (10 : ℝ) ^ 41 < 43.7 ^ 25 := by
  constructor <;> norm_num

theorem giant_gravity_ratio : (0.0458 : ℝ) < 2 / 43.65 ∧ (2 : ℝ) / 43.65 < 0.0459 := by
  constructor <;> norm_num

theorem spectroscopic_parallax_dwarf : ((9.83 : ℝ) - 4.83 + 5) / 5 = 2 := by norm_num

theorem spectroscopic_parallax_giant :
    ((9.83 : ℝ) - 0.83 + 5) / 5 = 2.8 ∧ (630 : ℝ) ^ 5 < 10 ^ 14 ∧ (10 : ℝ) ^ 14 < 631 ^ 5 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

theorem magnitude_error_factor : (1.2589 : ℝ) ^ 10 < 10 ∧ (10 : ℝ) < 1.2590 ^ 10 := by
  constructor <;> norm_num

theorem extinction_factor : (1.584 : ℝ) ^ 5 < 10 ∧ (10 : ℝ) < 1.585 ^ 5 := by
  constructor <;> norm_num

theorem alpha_cen_spec_distance (d : ℝ) (hd : 0 < d) (h : d ^ 125 = 10 ^ 4) : d < 1.08 := by
  by_contra hc
  push_neg at hc
  have : (1.08 : ℝ) ^ 125 ≤ d ^ 125 := pow_le_pow_left₀ (by norm_num) hc 125
  rw [h] at this
  norm_num at this

/-- Parallax of α Cen (mas): 747.17 ± 0.61 (published). -/
def parallaxBar : Bar := pm 747.17 0.61
axiom parallax : ℝ
axiom parallax_bar : parallaxBar.mem parallax

theorem spectroscopic_parallax_outside_error_bar (d : ℝ) (hd : 0 < d) (h : d ^ 125 = 10 ^ 4) :
    d < 1000 / parallax ∧ (1.337 : ℝ) < 1000 / parallax := by
  have hp : (747.17 - 0.61 : ℝ) ≤ parallax ∧ parallax ≤ 747.17 + 0.61 := parallax_bar
  obtain ⟨a, b⟩ := hp
  norm_num at a b
  have hpos : 0 < parallax := by linarith
  have hd1 := alpha_cen_spec_distance d hd h
  have k : (1.337 : ℝ) < 1000 / parallax := by
    rw [lt_div_iff₀ hpos]; nlinarith
  exact ⟨by linarith, k⟩

end WikiPhysics.LuminosityClass
