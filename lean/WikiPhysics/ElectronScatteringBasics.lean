import WikiPhysics.Basic

/-!
# Electron scattering (פיזור אלקטרונים)

**Experimental axiom:** the charge radius of the proton from electron scattering (PRad, Xiong et al., Nature 575, 147,
2019): `0.831 ± 0.007 (stat) ± 0.012 (syst) fm`. Both errors are published; their linear sum `± 0.019` is **our** choice.
* `muonic_within_error_bar`: the central value from muonic hydrogen, 0.84087 fm, lies inside the bar;
* `older_compilation_excluded`: the 2014 compilation value 0.8751 fm lies outside;
* `point_proton_excluded`, and `dipole_fit_excluded`: the old empirical dipole fit (0.811 fm) lies just outside.

Derivations: `recoil` (energy after elastic scattering, from energy and momentum conservation), `sphere_mean_square`.
Numbers: wavelengths at 200 keV and 100 MeV, first diffraction zero of lead, recoil at 188 MeV, Poisson regimes
are quoted only in the article.

Not checked: the form-factor integrals, the Mott cross-section, and the figure.
* `momentum`: (T + m)² − m² = T² + 2Tm. `mott_188`: point cross-section 2.44e-5 fm²/sr with recoil; `count_rate`; `q2_188`: q² = 1.51 fm⁻² and F² = 0.68 for r = 0.84 fm (first order).
* `bjorken`: (xP + q)² = 0 with P² neglected gives x = Q²/(2P·q); `bjorken_example`: 0.117 with sin 3° as a decimal. The Mott formula itself is not derived.
-/

namespace WikiPhysics.ElectronScatteringBasics

open WikiPhysics

noncomputable section

axiom rp : ℝ
/-- fm -/
axiom rp_measured : (pm 0.831 0.019).mem rp

theorem muonic_within_error_bar : (pm 0.831 0.019).mem (0.84087 : ℝ) := by
  constructor
  · show (0.831 : ℝ) - 0.019 ≤ 0.84087
    norm_num
  · show (0.84087 : ℝ) ≤ 0.831 + 0.019
    norm_num

theorem older_compilation_excluded : rp < 0.8751 := by
  have h : rp ≤ (0.831 : ℝ) + 0.019 := rp_measured.2
  linarith

theorem point_proton_excluded : 0 < rp := by
  have h : (0.831 : ℝ) - 0.019 ≤ rp := rp_measured.1
  linarith

/-- dipole fit: `r² = 12/0.71 GeV⁻²`, with `ħc = 0.19733 GeV fm` -/
theorem dipole_fit_excluded (r : ℝ) (hr : 0 < r) (h : r ^ 2 = 12 / 0.71 * 0.19733 ^ 2) : r < rp := by
  have h1 : (0.831 : ℝ) - 0.019 ≤ rp := rp_measured.1
  have h2 : r < (0.8115 : ℝ) := by
    by_contra hc
    push_neg at hc
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 0.8115) hc 2
    rw [h] at this; norm_num at this
  linarith

/-- units `c = 1`, electron mass neglected; `x = cos θ`; energy `E + M = E' + W`, momentum `P² = E² + E'² − 2EE'x`,
`W² = P² + M²` -/
theorem recoil (E E' M W x : ℝ) (h1 : E + M = E' + W) (h2 : W ^ 2 = E ^ 2 + E' ^ 2 - 2 * E * E' * x + M ^ 2) :
    E' * (M + E * (1 - x)) = E * M := by
  have hW : W = E + M - E' := by linarith
  subst hW
  nlinarith

theorem recoil_example : (156.6 : ℝ) < 188 / (1 + 188 / 938.27) ∧ 188 / (1 + 188 / 938.27) < (156.7 : ℝ) := by
  constructor <;> norm_num

/-- mean square radius of a uniform ball: `∫ r⁴ / ∫ r² = 3R²/5` -/
theorem sphere_mean_square (R : ℝ) (hR : R ≠ 0) : (R ^ 5 / 5) / (R ^ 3 / 3) = 3 / 5 * R ^ 2 := by
  field_simp

/-- 200 keV, wavelength in pm: `λ² (T² + 2Tm) = (hc)²`, in eV and pm -/
theorem microscope_wavelength (l : ℝ) (hl : 0 < l) (h : l ^ 2 * (200000 ^ 2 + 2 * 200000 * 510999) = 1239840 ^ 2) :
    (2.50 : ℝ) < l ∧ l < (2.52 : ℝ) := by
  norm_num at h
  constructor <;> nlinarith

/-- `sin (θ/2) = q ħc/(2E)` for lead (7.1 fm) at 250 MeV -/
theorem lead_zero : (0.249 : ℝ) < 4.4934 / 7.1 * 197.327 / 500 ∧ 4.4934 / 7.1 * 197.327 / 500 < (0.251 : ℝ) := by
  constructor <;> norm_num

theorem momentum (T m : ℝ) : (T + m) ^ 2 - m ^ 2 = T ^ 2 + 2 * T * m := by ring

theorem mott_188 : |((1.44 / (2 * 188 * (1 / 2))) ^ 2 * (1 / 2) * 0.833 / 1e-5 : ℝ) - 2.44| < 0.01 := by rw [abs_lt]; constructor <;> norm_num

theorem count_rate : |(6.24e12 * 1e21 * 2.44e-31 * 0.01 : ℝ) - 15| < 0.5 := by rw [abs_lt]; constructor <;> norm_num

theorem q2_188 : |(4 * 188 * 156.6 * (1 / 2) / 197.327 ^ 2 : ℝ) - 1.51| < 0.01 ∧ |((1 - 1.51 * 0.84 ^ 2 / 6) ^ 2 : ℝ) - 0.68| < 0.01 := by
  constructor <;> (rw [abs_lt]; constructor <;> norm_num)

theorem bjorken (x Pq Q2 : ℝ) (hP : Pq ≠ 0) (h : 2 * x * Pq - Q2 = 0) : x = Q2 / (2 * Pq) := by
  rw [eq_div_iff (mul_ne_zero two_ne_zero hP)]; linarith

theorem bjorken_example : |(4 * 20 * 10 * 0.052336 ^ 2 / (2 * 0.93827 * 10) : ℝ) - 0.117| < 0.001 := by rw [abs_lt]; constructor <;> norm_num

end

end WikiPhysics.ElectronScatteringBasics
