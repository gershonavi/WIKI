import Mathlib

/-!
# Critical opalescence — אופלסצנציה קריטית

* `vdw_stiffness`: for the reduced van der Waals isotherm the slope at V = 1 is −6(T − 1).
* `rayleigh_limit`: with the ideal-gas compressibility 1/(n kT), Einstein's turbidity becomes
  Rayleigh's 32π³(n_r − 1)²/(3 n λ⁴).
* `lorentz_lorenz_slope`: with ε = (1 + 2L)/(1 − L), L·dε/dL = (ε − 1)(ε + 2)/3.
* `co2_compressibility`, `co2_fluctuation`: κ_T = 1/(6 P_c t) at t = 10⁻⁴ and the relative density
  fluctuation (squared) in a (100 nm)³ cube.
* `co2_optics`, `co2_turbidity`: ρ∂ε/∂ρ ≈ 0.243 and the Einstein turbidity ≈ 74 m⁻¹ at 500 nm.
* `oz_partial_fractions`: the polynomial division behind the Puglielli–Ford integral.
* `fisher_gamma`: γ = ν(2 − η) = 1.2371 from the 3D Ising values.

One experimental axiom: ν(CO₂) = 0.633 ± 0.010 (Lunacek & Cannell 1971, published bar, as quoted by
Garrabos et al., cond-mat/0512456). `ising_nu_within_error_bar` and `mean_field_nu_excluded` compare it
with 0.62997 and 1/2. The van der Waals estimate uses γ = 1; it is not a prediction for real CO₂.
-/

namespace WikiPhysics.CriticalOpalescence

noncomputable section

open Real

theorem vdw_stiffness (T : ℝ) : -(24 * T) / (3 * 1 - 1) ^ 2 + 6 / 1 ^ 3 = -6 * (T - 1) := by ring

theorem rayleigh_limit (n kT lam nr : ℝ) (h1 : n ≠ 0) (h2 : kT ≠ 0) (h3 : lam ≠ 0) :
    8 * π ^ 3 / (3 * lam ^ 4) * (kT * (1 / (n * kT))) * (2 * (nr - 1)) ^ 2
      = 32 * π ^ 3 * (nr - 1) ^ 2 / (3 * n * lam ^ 4) := by
  first | (field_simp; ring) | field_simp

theorem lorentz_lorenz_slope (L : ℝ) (h : 1 - L ≠ 0) :
    L * (3 / (1 - L) ^ 2)
      = ((1 + 2 * L) / (1 - L) - 1) * ((1 + 2 * L) / (1 - L) + 2) / 3 := by
  have e1 : (1 + 2 * L) / (1 - L) - 1 = 3 * L / (1 - L) := by
    rw [div_sub_one h]; congr 1; ring
  have e2 : (1 + 2 * L) / (1 - L) + 2 = 3 / (1 - L) := by
    rw [div_add' _ _ _ h]; congr 1; ring
  rw [e1, e2]
  first | (field_simp; ring) | field_simp

def kappa (t : ℝ) : ℝ := 1 / (6 * 7.377e6 * t)

theorem co2_compressibility : (2.259e-4 : ℝ) < kappa 1e-4 ∧ kappa 1e-4 < 2.260e-4 := by
  unfold kappa; constructor <;> norm_num

theorem co2_fluctuation :
    (9.48e-4 : ℝ) < 1.380649e-23 * 304.16 * kappa 1e-4 / 1e-21 ∧
      1.380649e-23 * 304.16 * kappa 1e-4 / 1e-21 < (9.49e-4 : ℝ) ∧
      (0.030 : ℝ) ^ 2 < 9.48e-4 ∧ (9.49e-4 : ℝ) < 0.031 ^ 2 := by
  unfold kappa; refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

def L0 : ℝ := 10.62e-3 * 6.6
def eps : ℝ := (1 + 2 * L0) / (1 - L0)

theorem co2_optics :
    (1.226 : ℝ) < eps ∧ eps < 1.2262 ∧
      (0.2431 : ℝ) < (eps - 1) * (eps + 2) / 3 ∧ (eps - 1) * (eps + 2) / 3 < (0.2433 : ℝ) := by
  unfold eps L0; refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

theorem co2_turbidity :
    (74 : ℝ) < 8 * π ^ 3 / 3 * (9.487e-25) * 0.2432 ^ 2 / 6.25e-26 ∧
      8 * π ^ 3 / 3 * (9.487e-25) * 0.2432 ^ 2 / 6.25e-26 < (74.5 : ℝ) := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have l : (3.1415 : ℝ) ^ 3 < π ^ 3 := by gcongr
  have u : π ^ 3 < (3.1416 : ℝ) ^ 3 := by gcongr
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith

/-- (1 + x²)·α² = (−αx − (1+α))·(1 + α(1−x)) + (2α² + 2α + 1): division used in F(α). -/
theorem oz_partial_fractions (a x : ℝ) :
    (1 + x ^ 2) * a ^ 2 = (-(a * x) - (1 + a)) * (1 + a * (1 - x)) + (2 * a ^ 2 + 2 * a + 1) := by
  ring

theorem fisher_gamma :
    (1.2370 : ℝ) < 0.62997 * (2 - 0.03630) ∧ 0.62997 * (2 - 0.03630) < (1.2371 : ℝ) := by
  constructor <;> norm_num

/-- measured correlation-length exponent of CO₂ -/
axiom nuCO2 : ℝ
/-- Lunacek & Cannell 1971: 0.633 ± 0.010 -/
axiom nuCO2_bar : |nuCO2 - 0.633| ≤ 0.010

theorem ising_nu_within_error_bar : |(0.62997 : ℝ) - 0.633| ≤ 0.010 := by
  rw [abs_le]; constructor <;> norm_num

theorem mean_field_nu_excluded : nuCO2 ≠ 1 / 2 := by
  intro h
  have := nuCO2_bar
  rw [h, abs_le] at this
  linarith [this.1]

end

end WikiPhysics.CriticalOpalescence
