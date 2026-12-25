import WikiPhysics.Basic

/-!
# Cathodoluminescence (קתודולומינסנציה)

**No experimental axiom.** The article's numbers (pair-creation energy from Klein's rule,
number of pairs per primary electron, emission wavelength of GaN, generation rate) are
evaluations with typical inputs; the measured pair energies quoted in the article and in
the figure are literature values used for illustration, without a stated error bar.

Checks:
* `klein_gan`: Klein's rule `E_eh = (14/5) E_g + 0.6 eV` gives 10.12 eV for GaN (`E_g = 3.4 eV`);
* `pairs_per_electron`: a 10 keV electron that deposits 80 % of its energy makes
  `8000/10.12 ∈ (790, 791)` pairs;
* `wavelength_gan`: `λ = hc/E`, with `hc = 1239.84 eV·nm`, gives `∈ (364.6, 364.7)` nm;
* `hc_value`: `h c / e = 1239.84…×10⁻⁹ eV·m` from the exact SI constants, in
  `(1239.84e-9, 1239.85e-9)`;
* `generation_rate`: a 1 nA beam gives `(10⁻⁹/e)·790 ∈ (4.93, 4.94)×10¹²` pairs per second;
* `everhart_hoff_surface`: the Everhart–Hoff depth-dose polynomial
  `0.60 + 6.21y − 12.40y² + 5.69y³` is 0.60 at the surface and has its maximum where
  `6.21 − 24.80y + 17.07y² = 0` (derivative checked).
-/

namespace WikiPhysics.Cathodoluminescence

open WikiPhysics

theorem klein_gan : (14:ℝ) / 5 * 3.4 + 0.6 = 10.12 := by norm_num

theorem pairs_per_electron :
    (790:ℝ) < 10000 * 0.8 / 10.12 ∧ 10000 * (0.8:ℝ) / 10.12 < 791 := by
  constructor <;> norm_num

theorem wavelength_gan : (364.6:ℝ) < 1239.84 / 3.4 ∧ (1239.84:ℝ) / 3.4 < 364.7 := by
  constructor <;> norm_num

theorem hc_value : (1239.84e-9:ℝ) < h * c / e ∧ h * c / e < 1239.85e-9 := by
  simp only [h, c, e]
  constructor <;> norm_num

theorem generation_rate :
    (4.93e12:ℝ) < 1e-9 / e * 790 ∧ 1e-9 / e * 790 < (4.94e12:ℝ) := by
  simp only [e]
  constructor <;> norm_num

theorem everhart_hoff_derivative (y : ℝ) :
    HasDerivAt (fun x : ℝ => 0.60 + 6.21 * x - 12.40 * x ^ 2 + 5.69 * x ^ 3)
      (6.21 - 24.80 * y + 17.07 * y ^ 2) y := by
  have h1 := ((hasDerivAt_id' y).const_mul (6.21:ℝ)).const_add (0.60:ℝ)
  have h2 := (hasDerivAt_pow 2 y).const_mul (12.40:ℝ)
  have h3 := (hasDerivAt_pow 3 y).const_mul (5.69:ℝ)
  have h4 := (h1.sub h2).add h3
  convert h4 using 1
  · funext x; simp
  · push_cast; ring

theorem everhart_hoff_surface : (0.60:ℝ) + 6.21 * 0 - 12.40 * 0 ^ 2 + 5.69 * 0 ^ 3 = 0.60 := by
  norm_num

end WikiPhysics.Cathodoluminescence
