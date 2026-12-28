import Mathlib

/-!
# X-ray scattering — פיזור קרני רנטגן

* `thomson`: (8π/3) r_e² lies between 6.65e-29 and 6.66e-29 m².
* `carbon_electrons_within_error_bar`: the measured mass scattering coefficient of carbon gives between 5.6
  and 6.4 electrons per atom, so the integer 6 is the only one allowed (`only_six`).
* `hydrogen_form_factor`: simplification to 1/(1 + q²a²/4)²; `quarter`: value 1/4 at q = 2/a.
* `bragg`: q = 2πn/d with q = 4π sin θ/λ is nλ = 2 d sin θ.
* `silicon_sine`: a = 5.4310 Å and λ = 1.5406 Å give sin θ between 0.2456 and 0.2457.
* `debye_distance`, `sphere_gyration`, `guinier_exponent`, `mesopore`, `compton_length`, `backscatter`.

Experimental axiom: Barkla's mass scattering coefficient for carbon, 0.20 cm²/g (from memory); the bar
± 0.01 is ours, the original papers quote it only as "about 0.2".
Not proved: the radiation formula, the angular averages, the Fourier integral of hydrogen.
* `compton_kinematics`: energy and momentum conservation give m(E₁ − E₂) = E₁E₂(1 − cos). `laue_first_zero`, `scherrer`: width of a 10 nm crystal.
* Second experimental axiom: radius of gyration of lysozyme from the consensus SAXS profile, 14.64 ± 0.05 Å (published error, PMC9629491). `lysozyme_sphere_excluded`: a dry sphere of the same mass, 12.4 Å, is excluded.
* `silicon_certificate`: a = 5.431109 Å (NIST SRM 640g) and λ = 1.5405929 Å agree with the rounded inputs to 1e-4.
* `contrast`: excess electrons of lysozyme in water and the intensity ratio (rounded densities).
-/

namespace WikiPhysics.XRayScattering

noncomputable section

open Real

def re : ℝ := 2.8179403e-15

def sigmaT : ℝ := 8 * π / 3 * re ^ 2

theorem thomson : (6.65e-29 : ℝ) < sigmaT ∧ sigmaT < (6.66e-29 : ℝ) := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  unfold sigmaT re
  constructor <;> nlinarith

theorem proton_ratio : (3.3e6 : ℝ) < 1836 ^ 2 ∧ (1836 : ℝ) ^ 2 < 3.4e6 := by constructor <;> norm_num

axiom muC : ℝ
/-- scattering cross-section of one gram of carbon in cm²; our bar -/
axiom muC_bar : |muC - 0.20| ≤ 0.01

/-- electrons per carbon atom; σ_T is converted to cm² -/
def nC : ℝ := muC * 12.011 / (sigmaT * 1e4 * 6.02214076e23)

theorem carbon_electrons_within_error_bar : (5.6 : ℝ) < nC ∧ nC < (6.4 : ℝ) := by
  have b := abs_le.mp muC_bar
  obtain ⟨l, u⟩ := thomson
  have p : 0 < sigmaT * 1e4 * 6.02214076e23 := by
    have : 0 < sigmaT := by linarith
    positivity
  unfold nC
  constructor
  · rw [lt_div_iff₀ p]; linarith [b.1]
  · rw [div_lt_iff₀ p]; linarith [b.2]

theorem only_six (n : ℕ) (h : |nC - n| ≤ 0.4) : n = 6 := by
  obtain ⟨l, u⟩ := carbon_electrons_within_error_bar
  have b := abs_le.mp h
  have h1 : (5 : ℝ) < n := by linarith [b.2]
  have h2 : (n : ℝ) < 7 := by linarith [b.1]
  have h3 : 5 < n := by exact_mod_cast h1
  have h4 : n < 7 := by exact_mod_cast h2
  omega

theorem hydrogen_form_factor (a q : ℝ) (ha : 0 < a) (hq : 0 < q) :
    4 / (a ^ 3 * q) * (2 * (2 / a) * q / ((2 / a) ^ 2 + q ^ 2) ^ 2)
      = 1 / (1 + q ^ 2 * a ^ 2 / 4) ^ 2 := by
  have h1 : a ≠ 0 := ha.ne'
  have h2 : q ≠ 0 := hq.ne'
  have e : (2 / a) ^ 2 + q ^ 2 = 4 / a ^ 2 * (1 + q ^ 2 * a ^ 2 / 4) := by
    field_simp
    ring
  have h3 : 1 + q ^ 2 * a ^ 2 / 4 ≠ 0 := by positivity
  rw [e]
  generalize 1 + q ^ 2 * a ^ 2 / 4 = w at h3 ⊢
  field_simp
  try norm_num

theorem quarter (a : ℝ) (ha : a ≠ 0) : 1 / (1 + (2 / a) ^ 2 * a ^ 2 / 4) ^ 2 = 1 / 4 := by
  have e : (2 / a) ^ 2 * a ^ 2 = 4 := by
    rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 ha)]; norm_num
  rw [e]; norm_num

theorem bragg (s l d n : ℝ) (hl : l ≠ 0) (hd : d ≠ 0) (h : 4 * π * s / l = 2 * π * n / d) :
    n * l = 2 * d * s := by
  have hp := Real.pi_ne_zero
  rw [div_eq_div_iff hl hd] at h
  have k : (2 * π) * (n * l) = (2 * π) * (2 * d * s) := by linarith
  exact mul_left_cancel₀ (by positivity) k

theorem silicon_sine : (0.2456 : ℝ) < 1.5406 * Real.sqrt 3 / (2 * 5.4310) ∧
    1.5406 * Real.sqrt 3 / (2 * 5.4310) < (0.2457 : ℝ) := by
  have l : (1.7320 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have u : Real.sqrt 3 < (1.7321 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith

theorem debye_distance : (1.50 : ℝ) < 7.73 / 5.15 ∧ (7.73 : ℝ) / 5.15 < 1.51 := by
  constructor <;> norm_num

theorem sphere_gyration (R : ℝ) (h : R ≠ 0) : (R ^ 5 / 5) / (R ^ 3 / 3) = 3 / 5 * R ^ 2 := by
  field_simp

theorem guinier_exponent : (3 : ℝ) / 5 * 5 ^ 2 = 15 ∧ (0.2 : ℝ) ^ 2 * 15 / 3 = 0.2 := by
  constructor <;> norm_num

theorem mesopore : (0.0192 : ℝ) < 0.15406 / (2 * 4) ∧ (0.15406 : ℝ) / (2 * 4) < 0.0193 := by
  constructor <;> norm_num

theorem compton_length :
    (2.426e-12 : ℝ) < 6.62607015e-34 / (9.1093837e-31 * 299792458) ∧
    6.62607015e-34 / (9.1093837e-31 * 299792458) < (2.427e-12 : ℝ) := by
  constructor <;> norm_num

theorem backscatter : (71.8 : ℝ) < 100 / (1 + 2 * (100 / 511)) ∧
    (100 : ℝ) / (1 + 2 * (100 / 511)) < 71.9 := by constructor <;> norm_num

theorem compton_kinematics (E1 E2 m c2 p2 : ℝ) (hp : p2 = E1 ^ 2 + E2 ^ 2 - 2 * E1 * E2 * c2)
    (h : (E1 + m - E2) ^ 2 = p2 + m ^ 2) : m * (E1 - E2) = E1 * E2 * (1 - c2) := by
  rw [hp] at h; linarith [h, show (E1 + m - E2) ^ 2 = E1 ^ 2 + E2 ^ 2 + m ^ 2 + 2 * m * (E1 - E2) - 2 * E1 * E2 by ring]

theorem laue_first_zero (N d : ℝ) (hN : N ≠ 0) (hd : d ≠ 0) : Real.sin (N * (2 * π / (N * d)) * d / 2) = 0 := by
  have e : N * (2 * π / (N * d)) * d / 2 = π := by field_simp
  rw [e, Real.sin_pi]

theorem scherrer : |(0.9 * 0.15406 / (10 * 0.9694) : ℝ) - 0.0143| < 0.0001 := by rw [abs_lt]; constructor <;> norm_num

theorem silicon_certificate : |(1.5405929 / 5.431109 : ℝ) - 1.5406 / 5.4310| < 1e-4 := by rw [abs_lt]; constructor <;> norm_num

/-- radius of gyration of lysozyme, Å -/
axiom RgLys : ℝ
/-- published: 14.64 ± 0.05 Å -/
axiom RgLys_bar : |RgLys - 14.64| ≤ 0.05

/-- R³ of a dry sphere in Å³, from 4π/3 R³ = V; mass 14300 g/mol, 0.73 cm³/g -/
def dryCube : ℝ := 14300 * 0.73 / 6.02214076e23 * 1e24 * 3 / (4 * π)

theorem lysozyme_sphere_excluded (Rs Rg : ℝ) (hR : 0 < Rs) (hc : Rs ^ 3 = dryCube) (hg : 0 < Rg) (h : Rg ^ 2 = 3 / 5 * Rs ^ 2) :
    Rg < RgLys - 1.5 := by
  have b := (abs_le.mp RgLys_bar).1
  have h1 := Real.pi_gt_d4
  have hd : dryCube < (16.2 : ℝ) ^ 3 := by
    unfold dryCube
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have hr : Rs < 16.2 := by
    by_contra hh
    push_neg at hh
    have : (16.2 : ℝ) ^ 3 ≤ Rs ^ 3 := pow_le_pow_left₀ (by norm_num) hh 3
    linarith
  have hs : Rs ^ 2 < (262.5 : ℝ) := by nlinarith
  have hq : Rg < 12.6 := by
    by_contra hh
    push_neg at hh
    nlinarith
  linarith

theorem contrast : |((430 - 334) * 17.3 : ℝ) - 1660| < 2 ∧ |((1660 / 7400) ^ 2 : ℝ) - 0.05| < 0.001 := by
  constructor <;> (rw [abs_lt]; constructor <;> norm_num)

end

end WikiPhysics.XRayScattering
