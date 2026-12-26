import WikiPhysics.Basic

/-!
# Characteristic impedance (עכבה אופיינית (קווי תמסורת))

* **Measured constants (published CODATA 2022 bars).** The vacuum permeability
  `μ0 = 1.25663706127(20) × 10⁻⁶ N/A²` and the vacuum permittivity
  `ε0 = 8.8541878188(14) × 10⁻¹² F/m`. Since the 2019 SI redefinition both are measured
  (through the fine-structure constant), so they are axioms with their published one-sigma bars.
* **Free-space impedance.** `eta0 = μ0 c` is proved to lie in (376.7303133, 376.7303136) Ω,
  `1/(ε0 c)` is proved to lie in the same interval (`free_space_within_error_bar`), and
  `eta0` is shown to lie strictly between 119.9 π and 120 π (so "120 π" is only a rounding).
  The agreement of the two CODATA forms is a consistency check, not an independent test:
  CODATA itself enforces `μ0 ε0 c² = 1`.
* **Coaxial cable (RG-58-like).** Inner diameter 0.81 mm, dielectric diameter 2.95 mm,
  polyethylene `εr = 2.25`. The theory `Z0 = (eta0 / (2 π √εr)) ln(D/d)` is proved to lie in
  (51.4, 51.9) Ω; the logarithm is bounded with `1 - 1/x ≤ ln x ≤ x - 1` and Mathlib's bounds on
  `ln 2`. The "measured" axiom `Z0_rg58` is the manufacturers' nominal `50 ± 2 Ω`. This bar is
  **ours** (a catalogue tolerance, not a measurement with a published uncertainty), and the
  dimensions are approximate catalogue values. `coax_within_error_bar` proves the prediction lies
  in the bar; `air_outside_error_bar` proves that the formula without the dielectric (√εr = 1)
  falls outside it.
* **Exact algebra.** The forward wave `V₊ e^{-γz}` has derivative `-γ V(z)` (complex variable);
  with `γ = Z/Z0` and `Z0² = Z/Y` the telegrapher's equations hold and `γ² = Z Y`;
  the lossless limit `Z0² = L/C`; the coax identity `L C = μ ε`; `√(L/C) = 1/(v C)`;
  the reflection coefficient `Γ = (ZL - Z0)/(ZL + Z0)` from the boundary conditions;
  the quarter-wave rule `Z_in = Z0²/ZL`; the infinite resistive ladder (golden ratio) and its
  Fibonacci iterates.
* **Arithmetic.** Γ = 0.2, VSWR = 1.5 and 4 % reflected power for a 75 Ω load on 50 Ω;
  Γ = 0.2 + 0.4 i for 50 + 50 i Ω; √(50 · 100) ∈ (70.71, 70.72); and
  `1/(v C)` ≈ 50.04 Ω for v = 0.66 c and C = 101 pF/m.
* **Not checked.** The low-loss expansions, skin-effect attenuation, the microstrip and twin-lead
  formulas, the discrete LC ladder dispersion and the bandwidth figures are not computed here.
-/

namespace WikiPhysics.CharacteristicImpedance
open WikiPhysics

noncomputable section

/-! ## Measured constants -/

/-- Vacuum magnetic permeability, N/A². -/
axiom mu0 : ℝ
/-- CODATA 2022: μ0 = 1.25663706127(20) × 10⁻⁶ N/A². -/
axiom mu0_bar : (pm 1.25663706127e-6 2e-16).mem mu0

/-- Vacuum electric permittivity, F/m. -/
axiom eps0 : ℝ
/-- CODATA 2022: ε0 = 8.8541878188(14) × 10⁻¹² F/m. -/
axiom eps0_bar : (pm 8.8541878188e-12 1.4e-21).mem eps0

/-- Impedance of free space, Ω. -/
def eta0 : ℝ := mu0 * c

theorem eta0_bounds : (376.7303133 : ℝ) < eta0 ∧ eta0 < 376.7303136 := by
  obtain ⟨h1, h2⟩ := mu0_bar
  simp only [pm] at h1 h2
  unfold eta0 c
  constructor <;> linarith

theorem eps0_pos : 0 < eps0 := by
  obtain ⟨h1, _⟩ := eps0_bar
  simp only [pm] at h1
  have : (0 : ℝ) < 8.8541878188e-12 - 1.4e-21 := by norm_num
  linarith

theorem inv_eps0_c_bounds :
    (376.7303133 : ℝ) < 1 / (eps0 * c) ∧ 1 / (eps0 * c) < 376.7303136 := by
  obtain ⟨h1, h2⟩ := eps0_bar
  simp only [pm] at h1 h2
  have hp : 0 < eps0 * c := mul_pos eps0_pos (by unfold c; norm_num)
  constructor
  · rw [lt_div_iff₀ hp]; unfold c; nlinarith
  · rw [div_lt_iff₀ hp]; unfold c; nlinarith

/-- `μ0 c` and `1/(ε0 c)` agree to within 3 × 10⁻⁷ Ω. -/
theorem free_space_within_error_bar : |eta0 - 1 / (eps0 * c)| ≤ 3e-7 := by
  obtain ⟨a1, a2⟩ := eta0_bounds
  obtain ⟨b1, b2⟩ := inv_eps0_c_bounds
  rw [abs_le]; constructor <;> linarith

/-- "120 π Ω" is a rounding: the true value lies between 119.9 π and 120 π. -/
theorem eta0_vs_120pi : 119.9 * Real.pi < eta0 ∧ eta0 < 120 * Real.pi := by
  obtain ⟨a1, a2⟩ := eta0_bounds
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  constructor <;> nlinarith

/-! ## Coaxial cable -/

/-- `ln(D/d)` for D = 2.95 mm, d = 0.81 mm. -/
def lnRatio : ℝ := Real.log (2.95 / 0.81)

theorem lnRatio_bounds : (1.2879 : ℝ) < lnRatio ∧ lnRatio < 1.2968 := by
  have hsplit : Real.log (2.95 / 0.81) = 2 * Real.log 2 - Real.log (3.24 / 2.95) := by
    rw [show (2.95 / 0.81 : ℝ) = (2 * 2) / (3.24 / 2.95) by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
    ring
  have hr : (0 : ℝ) < 3.24 / 2.95 := by norm_num
  have u := Real.log_le_sub_one_of_pos hr
  have l := Real.one_sub_inv_le_log_of_pos hr
  have e1 : (3.24 / 2.95 : ℝ) - 1 = 29 / 295 := by norm_num
  have e2 : (1 : ℝ) - (3.24 / 2.95)⁻¹ = 29 / 324 := by norm_num
  rw [e1] at u
  rw [e2] at l
  have l2a := Real.log_two_gt_d9
  have l2b := Real.log_two_lt_d9
  unfold lnRatio
  rw [hsplit]
  constructor <;> linarith

theorem sqrt_epsr : Real.sqrt 2.25 = 1.5 := by
  rw [show (2.25 : ℝ) = 1.5 ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- Coaxial line, `Z0 = eta0 / (2 π √εr) · ln(D/d)`, εr = 2.25. -/
def Z0coax : ℝ := eta0 / (2 * Real.pi * Real.sqrt 2.25) * lnRatio

/-- The same geometry with air instead of polyethylene (√εr = 1). -/
def Z0air : ℝ := eta0 / (2 * Real.pi) * lnRatio

theorem K_bounds :
    (39.97 : ℝ) < eta0 / (2 * Real.pi * 1.5) ∧ eta0 / (2 * Real.pi * 1.5) < 39.98 := by
  obtain ⟨a1, a2⟩ := eta0_bounds
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hp : 0 < 2 * Real.pi * 1.5 := by positivity
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

theorem Z0coax_bounds : (51.4 : ℝ) < Z0coax ∧ Z0coax < 51.9 := by
  obtain ⟨k1, k2⟩ := K_bounds
  obtain ⟨l1, l2⟩ := lnRatio_bounds
  unfold Z0coax
  rw [sqrt_epsr]
  constructor
  · have := mul_lt_mul'' k1 l1 (by norm_num) (by norm_num)
    linarith
  · have := mul_lt_mul'' k2 l2 (by linarith) (by linarith)
    linarith

/-- Nominal impedance of RG-58 cable, Ω. -/
axiom Z0_rg58 : ℝ
/-- Catalogue value 50 ± 2 Ω. **Our** bar (a manufacturing tolerance, not a measurement). -/
axiom Z0_rg58_bar : (pm 50 2).mem Z0_rg58

theorem coax_in_nominal_bar : (pm 50 2).mem Z0coax := by
  obtain ⟨a1, a2⟩ := Z0coax_bounds
  show (50 : ℝ) - 2 ≤ Z0coax ∧ Z0coax ≤ 50 + 2
  constructor <;> linarith

theorem coax_within_error_bar : |Z0coax - Z0_rg58| ≤ 3.9 := by
  obtain ⟨a1, a2⟩ := Z0coax_bounds
  obtain ⟨h1, h2⟩ := Z0_rg58_bar
  simp only [pm] at h1 h2
  rw [abs_le]; constructor <;> linarith

/-- Forgetting the dielectric (√εr = 1) gives more than 77 Ω, outside the bar. -/
theorem air_outside_error_bar : 52 < Z0air ∧ Z0_rg58 < Z0air := by
  obtain ⟨a1, a2⟩ := eta0_bounds
  obtain ⟨l1, l2⟩ := lnRatio_bounds
  obtain ⟨_, h2⟩ := Z0_rg58_bar
  simp only [pm] at h2
  have p2 := Real.pi_lt_d4
  have hK : (59.95 : ℝ) < eta0 / (2 * Real.pi) := by
    rw [lt_div_iff₀ (by positivity)]; nlinarith
  have := mul_lt_mul'' hK l1 (by norm_num) (by norm_num)
  unfold Z0air
  constructor <;> linarith

/-- Coax: `L C = μ ε`, so the wave speed `1/√(LC)` does not depend on the radii. -/
theorem coax_LC (μ ε l : ℝ) (hl : l ≠ 0) :
    (μ / (2 * Real.pi) * l) * (2 * Real.pi * ε / l) = μ * ε := by
  have hp : Real.pi ≠ 0 := Real.pi_pos.ne'
  first | (field_simp; ring) | field_simp

/-- `√(L/C) = 1/(v C)` with `v = 1/√(LC)`. -/
theorem z0_eq_inv_vC (L C : ℝ) (hL : 0 < L) (hC : 0 < C) :
    Real.sqrt (L / C) = 1 / ((1 / Real.sqrt (L * C)) * C) := by
  have hC' : C ≠ 0 := hC.ne'
  have hLC : Real.sqrt (L * C) = Real.sqrt (L / C) * C := by
    rw [show L * C = (L / C) * C ^ 2 by first | (field_simp; ring) | field_simp,
      Real.sqrt_mul (div_pos hL hC).le, Real.sqrt_sq hC.le]
  have hs : Real.sqrt (L / C) ≠ 0 := (Real.sqrt_pos.2 (div_pos hL hC)).ne'
  rw [hLC]
  first | (field_simp; ring) | field_simp

/-- RG-58 catalogue data: v = 0.66 c, C = 101 pF/m give about 50 Ω. -/
theorem rg58_from_C_and_v :
    (49.9 : ℝ) < 1 / (0.66 * c * 101e-12) ∧ 1 / (0.66 * c * 101e-12) < 50.2 := by
  unfold c
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

/-! ## Telegrapher's equations (complex phasors) -/

/-- The forward wave `V₊ e^{-γ z}` satisfies `dV/dz = -γ V`. -/
theorem forward_wave_deriv (Vp γ z : ℂ) :
    HasDerivAt (fun y : ℂ => Vp * Complex.exp (-γ * y))
      (-γ * (Vp * Complex.exp (-γ * z))) z := by
  have h := (((hasDerivAt_id' z).const_mul (-γ)).cexp).const_mul Vp
  convert h using 1
  ring

/-- With `γ = Z/Z0`, `-γ V = -Z (V/Z0)`: the first telegrapher equation for `I = V/Z0`. -/
theorem telegrapher_first (Z Z0 V : ℂ) : -(Z / Z0) * V = -Z * (V / Z0) := by ring

/-- With `Z0² = Z/Y`, `γ/Z0 = Y`: the second telegrapher equation. -/
theorem telegrapher_second (Z Y Z0 : ℂ) (hZ : Z ≠ 0) (hY : Y ≠ 0) (hZ0 : Z0 ^ 2 = Z / Y) :
    Z / Z0 / Z0 = Y := by
  rw [div_div, ← pow_two, hZ0]
  field_simp

/-- With `Z0² = Z/Y`, `γ = Z/Z0` obeys `γ² = Z Y`. -/
theorem gamma_sq (Z Y Z0 : ℂ) (hY : Y ≠ 0) (hZ : Z ≠ 0) (hZ0 : Z0 ^ 2 = Z / Y) :
    (Z / Z0) ^ 2 = Z * Y := by
  rw [div_pow, hZ0]
  first | (field_simp; ring) | field_simp

/-- Lossless line: `(jωL)/(jωC) = L/C`. -/
theorem lossless (L C ω : ℂ) (hC : C ≠ 0) (hω : ω ≠ 0) :
    (Complex.I * ω * L) / (Complex.I * ω * C) = L / C := by
  have hI := Complex.I_ne_zero
  first | (field_simp; ring) | field_simp

/-! ## Reflection and the quarter-wave transformer -/

/-- Boundary condition `Z0 (V₊ + V₋) = ZL (V₊ - V₋)` gives `Γ = (ZL - Z0)/(ZL + Z0)`. -/
theorem reflection (Z0 ZL Vp Vm : ℂ) (hp : Vp ≠ 0) (hs : ZL + Z0 ≠ 0)
    (h : Z0 * (Vp + Vm) = ZL * (Vp - Vm)) :
    Vm / Vp = (ZL - Z0) / (ZL + Z0) := by
  rw [div_eq_div_iff hp hs]
  linear_combination h

/-- Quarter-wave line: `Z0 (1 - Γ)/(1 + Γ) = Z0²/ZL`. -/
theorem quarter_wave (Z0 ZL : ℂ) (hL : ZL ≠ 0) (hs : ZL + Z0 ≠ 0) :
    Z0 * (1 - (ZL - Z0) / (ZL + Z0)) / (1 + (ZL - Z0) / (ZL + Z0)) = Z0 ^ 2 / ZL := by
  have h1 : 1 - (ZL - Z0) / (ZL + Z0) = 2 * Z0 / (ZL + Z0) := by
    first | (field_simp; ring) | field_simp
  have h2 : 1 + (ZL - Z0) / (ZL + Z0) = 2 * ZL / (ZL + Z0) := by
    first | (field_simp; ring) | field_simp
  rw [h1, h2]
  first | (field_simp; ring) | field_simp

/-- 75 Ω load on a 50 Ω line: Γ = 0.2, VSWR = 1.5, reflected power 4 %. -/
theorem example_75_on_50 :
    ((75 : ℝ) - 50) / (75 + 50) = 0.2 ∧ (1 + (0.2 : ℝ)) / (1 - 0.2) = 1.5 ∧
    (0.2 : ℝ) ^ 2 = 0.04 := by
  norm_num

/-- Load 50 + 50 i Ω on 50 Ω: Γ = 1/5 + (2/5) i. -/
theorem example_complex_load :
    ((50 + 50 * Complex.I) - 50) = (1 / 5 + 2 / 5 * Complex.I) * ((50 + 50 * Complex.I) + 50) := by
  linear_combination (-20 : ℂ) * Complex.I_sq

/-- Quarter-wave transformer from 100 Ω to 50 Ω: `√(50 · 100) ≈ 70.71 Ω`. -/
theorem quarter_wave_example : (70.71 : ℝ) < Real.sqrt (50 * 100) ∧ Real.sqrt (50 * 100) < 70.72 := by
  constructor
  · have h := Real.sqrt_lt_sqrt (by norm_num) (show (70.71 : ℝ) ^ 2 < 50 * 100 by norm_num)
    rwa [Real.sqrt_sq (by norm_num)] at h
  · have h := Real.sqrt_lt_sqrt (by norm_num) (show (50 * 100 : ℝ) < 70.72 ^ 2 by norm_num)
    rwa [Real.sqrt_sq (by norm_num)] at h

/-! ## Infinite ladder -/

/-- Infinite ladder of 1 Ω series and 1 Ω shunt resistors: `Z² - Z - 1 = 0`, solved by φ. -/
theorem ladder_golden : ((1 + Real.sqrt 5) / 2) ^ 2 - (1 + Real.sqrt 5) / 2 - 1 = 0 := by
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  linear_combination (1 / 4 : ℝ) * hs

/-- Iterating `Z ↦ 1 + Z/(1+Z)` from 2 gives Fibonacci ratios 5/3, 13/8, 34/21. -/
theorem ladder_iterates :
    (1 : ℝ) + 2 / (1 + 2) = 5 / 3 ∧ (1 : ℝ) + (5 / 3) / (1 + 5 / 3) = 13 / 8 ∧
    (1 : ℝ) + (13 / 8) / (1 + 13 / 8) = 34 / 21 := by
  norm_num

end

end WikiPhysics.CharacteristicImpedance
