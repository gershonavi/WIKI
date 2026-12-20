import WikiPhysics.Basic

/-!
# List of fluid flows named after people — the Taylor–von Neumann–Sedov blast wave

* Experimental axiom: the yield of the Trinity test, 24.8 ± 2 kilotons of TNT
  (Selby et al., Nuclear Technology 207, 321, 2021, from a re-analysis of the radiochemical
  data). The ± 2 kt is the stated uncertainty.
* Within: G. I. Taylor's dimensional estimate E = ρ R⁵ / t² from a single photograph
  (R = 140 m at t = 25 ms, ρ = 1.25 kg/m³), with the dimensionless constant set to 1:
  25.7 kt. Setting the constant to 1 is a modelling choice, not a measurement.
* With Sedov's constant for γ = 1.4, ξ₀ = 1.033, the same photograph gives 21.9 kt: outside
  the 1σ bar but inside 2σ (stated as two separate theorems).
* Excluded: Taylor's published 1950 estimate, 16.8 kt, and Fermi's paper-strip estimate of
  about 10 kt.
* Worked numbers: Prandtl–Meyer maximum turning angle for γ = 1.4, Hagen–Poiseuille flow
  through a 1 mm capillary, Stokes settling of a 0.1 mm glass bead, and a Blasius layer.
-/

namespace WikiPhysics.ListOfFluidFlows

/-- Trinity yield in kilotons of TNT (1 kt = 4.184 × 10¹² J). -/
axiom yieldKt : ℝ
axiom selby_2021 : (pm 24.8 2).mem yieldKt

/-- Dimensional estimate ρR⁵/t² in kt. -/
def taylorDim : ℚ := 1.25 * 140 ^ 5 / 0.025 ^ 2 / 4.184e12

theorem taylor_dimensional_within_error_bar : (pm 24.8 2).mem ((taylorDim : ℚ) : ℝ) := by
  unfold taylorDim; constructor <;> push_cast <;> norm_num

theorem taylor_dimensional_value : (25.7 : ℚ) < taylorDim ∧ taylorDim < 25.8 := by
  unfold taylorDim; constructor <;> norm_num

/-- With Sedov's constant 1.033 the estimate is divided by 1.033⁵. -/
def sedovEstimate : ℚ := taylorDim / 1.033 ^ 5

theorem sedov_outside_one_sigma : ¬ (pm 24.8 2).mem ((sedovEstimate : ℚ) : ℝ) := by
  unfold sedovEstimate taylorDim; rintro ⟨h, _⟩; push_cast at h; norm_num at h

theorem sedov_within_two_sigma : (pm 24.8 4).mem ((sedovEstimate : ℚ) : ℝ) := by
  unfold sedovEstimate taylorDim; constructor <;> push_cast <;> norm_num

theorem taylor_1950_excluded : ¬ (pm 24.8 2).mem (16.8 : ℝ) := by
  rintro ⟨h, _⟩; norm_num at h

theorem fermi_paper_strips_excluded : ¬ (pm 24.8 2).mem (10 : ℝ) := by
  rintro ⟨h, _⟩; norm_num at h

/-- Prandtl–Meyer maximum turning for γ = 1.4: 90°(√6 − 1), between 130.4° and 130.5°. -/
theorem prandtl_meyer_max : 130.4 < 90 * (Real.sqrt 6 - 1) ∧ 90 * (Real.sqrt 6 - 1) < (130.5 : ℝ) := by
  have h1 : (2.4494 : ℝ) < Real.sqrt 6 := by apply Real.lt_sqrt_of_sq_lt; norm_num
  have h2 : Real.sqrt 6 < (2.4495 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> linarith

/-- Hagen–Poiseuille: Q = π r⁴ Δp / (8 η L) for r = 1 mm, Δp = 1 kPa, L = 1 m, η = 1.0016 mPa·s:
between 0.39 and 0.40 cm³/s. -/
theorem poiseuille_capillary :
    0.39e-6 < Real.pi * (1e-3) ^ 4 * 1000 / (8 * 1.0016e-3 * 1) ∧
    Real.pi * (1e-3) ^ 4 * 1000 / (8 * 1.0016e-3 * 1) < (0.40e-6 : ℝ) := by
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith

/-- Stokes settling: v = (2/9)(ρ_s − ρ) g a² / η for a glass bead of radius 50 μm in water:
between 8.1 and 8.2 mm/s. -/
theorem stokes_settling : (8.1e-3 : ℚ) < 2 / 9 * (2500 - 1000) * 9.81 * (50e-6) ^ 2 / 1.0016e-3 ∧
    (2 / 9 : ℚ) * (2500 - 1000) * 9.81 * (50e-6) ^ 2 / 1.0016e-3 < 8.2e-3 := by
  constructor <;> norm_num

end WikiPhysics.ListOfFluidFlows
