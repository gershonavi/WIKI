import WikiPhysics.Basic

/-!
# Rayleigh scattering — פיזור ריילי

**Experimental axiom:** the cross section of argon at 532 nm from the fit of Naus & Ubachs (Opt. Lett. 25 (2000) 347; fit formula as quoted in
arXiv:1202.1934), 4.548e-31 m², with their stated uncertainty of 1 %. The measurements cover 560–650 nm; the step to 532 nm uses their fit formula.
* `argon_within_error_bar`: σ = 24π³/(λ⁴N²)·((n²−1)/(n²+2))² with n − 1 = 2.68e-4 and N = 2.5469e25 m⁻³ lies inside the bar.

Theory: `cross_section` (power over intensity), `lorentz_lorenz_form` (α/ε₀ replaced by the refractive index), `sphere_form`, `ratio_law`,
`mean_phase` (∫(1+c²)dc/2 = 4/3), `oscillator` (steady solution of the spring model).
Arithmetic: `count_molecules`, `columns`, `water_factor`, `fibre`, `polarization_60`.

**Not checked:** the dipole power formula, the Lorentz–Lorenz relation, King factors, the exponentials of the table.
-/

namespace WikiPhysics.RayleighScatteringMain

noncomputable section

axiom sigma_Ar : ℝ
/-- m², published 1 % uncertainty -/
axiom sigma_Ar_bar : (pm 4.548e-31 0.0455e-31).mem sigma_Ar

def sigma (lam N n : ℝ) : ℝ := 24 * Real.pi ^ 3 / (lam ^ 4 * N ^ 2) * ((n ^ 2 - 1) / (n ^ 2 + 2)) ^ 2

theorem argon_within_error_bar : (pm 4.548e-31 0.0455e-31).mem (sigma 532e-9 2.5469e25 1.000268) := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have a : (3.1415 : ℝ) ^ 3 < Real.pi ^ 3 := pow_lt_pow_left₀ p1 (by norm_num) (by norm_num)
  have b : Real.pi ^ 3 < (3.1416 : ℝ) ^ 3 := pow_lt_pow_left₀ p2 (by linarith) (by norm_num)
  have key : sigma 532e-9 2.5469e25 1.000268 =
      Real.pi ^ 3 * (24 / ((532e-9) ^ 4 * (2.5469e25) ^ 2) * (((1.000268 : ℝ) ^ 2 - 1) / ((1.000268 : ℝ) ^ 2 + 2)) ^ 2) := by
    unfold sigma; ring
  have l : (0 : ℝ) < 24 / ((532e-9) ^ 4 * (2.5469e25) ^ 2) * (((1.000268 : ℝ) ^ 2 - 1) / ((1.000268 : ℝ) ^ 2 + 2)) ^ 2 := by norm_num
  rw [key]
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right a.le l.le)
    show (4.548e-31 : ℝ) - 0.0455e-31 ≤ _
    norm_num
  · refine le_trans (mul_le_mul_of_nonneg_right b.le l.le) ?_
    show _ ≤ (4.548e-31 : ℝ) + 0.0455e-31
    norm_num

/-- radiated power divided by incident intensity; w is the angular frequency, a the polarisability -/
theorem cross_section (w a E eps c' : ℝ) (hE : E ≠ 0) (he : eps ≠ 0) (hc : c' ≠ 0) :
    w ^ 4 * a ^ 2 * E ^ 2 / (12 * Real.pi * eps * c' ^ 3) / (1 / 2 * eps * c' * E ^ 2) =
      w ^ 4 * a ^ 2 / (6 * Real.pi * eps ^ 2 * c' ^ 4) := by
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  first | (field_simp; ring1) | (field_simp; norm_num) | field_simp

theorem lorentz_lorenz_form (L N lam : ℝ) (hN : N ≠ 0) (hl : lam ≠ 0) :
    8 * Real.pi ^ 3 / 3 * (3 / N * L) ^ 2 / lam ^ 4 = 24 * Real.pi ^ 3 / (lam ^ 4 * N ^ 2) * L ^ 2 := by
  first | (field_simp; ring1) | (field_simp; norm_num) | field_simp

theorem sphere_form (a L lam : ℝ) (hl : lam ≠ 0) :
    8 * Real.pi ^ 3 / 3 * (4 * Real.pi * a ^ 3 * L) ^ 2 / lam ^ 4 = 128 * Real.pi ^ 5 / 3 * a ^ 6 / lam ^ 4 * L ^ 2 := by
  first | (field_simp; ring1) | (field_simp; norm_num) | field_simp

theorem ratio_law : (4.35 : ℝ) < (650 / 450) ^ 4 ∧ (650 / 450 : ℝ) ^ 4 < 4.36 := by
  constructor <;> norm_num

theorem mean_phase : ((∫ c in (-1 : ℝ)..1, (1 + c ^ 2)) / 2 : ℝ) = 4 / 3 := by
  rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _) ((continuous_pow 2).intervalIntegrable _ _),
    integral_pow, intervalIntegral.integral_const]
  norm_num

theorem oscillator (w0 w f : ℝ) (h : w0 ^ 2 - w ^ 2 ≠ 0) :
    -(w ^ 2) * (f / (w0 ^ 2 - w ^ 2)) + w0 ^ 2 * (f / (w0 ^ 2 - w ^ 2)) = f := by
  have : -(w ^ 2) * (f / (w0 ^ 2 - w ^ 2)) + w0 ^ 2 * (f / (w0 ^ 2 - w ^ 2)) = f * ((w0 ^ 2 - w ^ 2) / (w0 ^ 2 - w ^ 2)) := by ring
  rw [this, div_self h, mul_one]

/-- N from the optical depth 0.097 at 550 nm (with π³ = 31.006) -/
theorem count_molecules : |32 * 31.006 * (2.778e-4) ^ 2 * 1.049 * 8430 / (3 * (550e-9) ^ 4 * 0.097) - (2.54e25 : ℝ)| < 0.01e25 := by
  rw [abs_lt]; constructor <;> norm_num

theorem columns : |101325 / 9.80665 / 0.0289652 * NA - (2.148e29 : ℝ)| < 0.001e29 := by
  unfold NA; rw [abs_lt]; constructor <;> norm_num

theorem water_factor : |3.34e28 * 4.05e-21 * 4.6e-10 - (0.0622 : ℝ)| < 0.0001 := by
  rw [abs_lt]; constructor <;> norm_num

theorem fibre : |0.8 / 0.85 ^ 4 - (1.533 : ℝ)| < 0.001 ∧ |0.8 / 1.55 ^ 4 - (0.1386 : ℝ)| < 0.0001 := by
  constructor <;> (rw [abs_lt]; constructor <;> norm_num)

theorem polarization_60 : (1 - (1 / 2 : ℝ) ^ 2) / (1 + (1 / 2) ^ 2) = 0.6 := by norm_num

end

end WikiPhysics.RayleighScatteringMain
