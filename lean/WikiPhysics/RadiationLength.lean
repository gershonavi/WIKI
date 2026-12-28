import WikiPhysics.Basic

/-!
# Radiation length (אורך קרינה)

Exact statements:
* `brems_integral`: `∫₀¹ (4/3 - 4/3 y + y²) dy = 1`, so an electron loses the fraction `dx/X₀` of its energy;
* `pair_integral`: `∫₀¹ (1 - 4/3 x(1-x)) dx = 7/9`;
* `energy_loss`: `E₀ e^{-kx}` solves `E' = -kE`;
* `lead_fit`: the compact formula gives 6.29-6.34 g/cm² for lead; the logarithm is bounded by proof, and the result is within the
  2.5 % that the Particle Data Group quotes for the formula around its table value 6.37;
* the mixture rule for PbWO₄, the Heitler shower, critical energies, scattering of a pion, the formation length.

No experimental axiom: the tabulated radiation lengths are themselves calculated (Tsai), not measured, so comparing the compact formula
with them is a check of a fit and not of an experiment. The SLAC measurement is described in words only.
Table values (6.37, 6.76, 34.24 g/cm², densities) are handbook values.
-/

namespace WikiPhysics.RadiationLength

noncomputable section

open Real

theorem brems_integral : ∫ y in (0 : ℝ)..1, (4 / 3 - 4 / 3 * y + y ^ 2) = 1 := by
  have h : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun y : ℝ => 4 / 3 * y - 2 / 3 * y ^ 2 + y ^ 3 / 3) (4 / 3 - 4 / 3 * x + x ^ 2) x := by
    intro x _
    have h1 := (hasDerivAt_id x).const_mul (4 / 3 : ℝ)
    have h2 := ((hasDerivAt_id x).pow 2).const_mul (2 / 3 : ℝ)
    have h3 := ((hasDerivAt_id x).pow 3).div_const (3 : ℝ)
    convert (h1.sub h2).add h3 using 1
    simp; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h (by apply Continuous.intervalIntegrable; fun_prop)]
  norm_num

theorem pair_integral : ∫ x in (0 : ℝ)..1, (1 - 4 / 3 * (x * (1 - x))) = 7 / 9 := by
  have h : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun y : ℝ => y - 2 / 3 * y ^ 2 + 4 / 9 * y ^ 3) (1 - 4 / 3 * (x * (1 - x))) x := by
    intro x _
    have h1 := hasDerivAt_id x
    have h2 := ((hasDerivAt_id x).pow 2).const_mul (2 / 3 : ℝ)
    have h3 := ((hasDerivAt_id x).pow 3).const_mul (4 / 9 : ℝ)
    convert (h1.sub h2).add h3 using 1
    simp; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h (by apply Continuous.intervalIntegrable; fun_prop)]
  norm_num

theorem energy_loss (E₀ k x : ℝ) : HasDerivAt (fun x => E₀ * exp (-k * x)) (-k * (E₀ * exp (-k * x))) x := by
  have h0 : HasDerivAt (fun x : ℝ => -k * x) (-k) x := by
    simpa using (hasDerivAt_id x).const_mul (-k)
  convert h0.exp.const_mul E₀ using 1; ring

/-- `ln(287/√82) = ½ ln(287²/82)`, and `287²/82 = 1004.5` lies close to `2¹⁰ = 1024` -/
def logLead : ℝ := log (287 ^ 2 / 82) / 2

theorem logLead_bounds : (3.455 : ℝ) < logLead ∧ logLead < (3.457 : ℝ) := by
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  have e : (287 ^ 2 / 82 : ℝ) = 2 ^ 10 * (82369 / 83968) := by norm_num
  have e2 : log (287 ^ 2 / 82 : ℝ) = 10 * log 2 + log (82369 / 83968) := by
    rw [e, log_mul (by norm_num) (by norm_num), log_pow]; norm_num
  have u : log (82369 / 83968 : ℝ) ≤ 82369 / 83968 - 1 := log_le_sub_one_of_pos (by norm_num)
  have l : 1 - (82369 / 83968 : ℝ)⁻¹ ≤ log (82369 / 83968 : ℝ) := one_sub_inv_le_log_of_pos (by norm_num)
  unfold logLead
  rw [e2]
  norm_num at u l
  constructor <;> linarith

def leadFit : ℝ := 716.4 * 207.2 / (82 * 83 * logLead)

theorem lead_fit : (6.29 : ℝ) < leadFit ∧ leadFit < (6.34 : ℝ) ∧ |leadFit - 6.37| < 0.025 * 6.37 := by
  have h := logLead_bounds
  have hp : 0 < 82 * 83 * logLead := by linarith [h.1]
  have a : (6.29 : ℝ) < leadFit := by
    unfold leadFit; rw [lt_div_iff₀ hp]; linarith [h.2]
  have b : leadFit < (6.34 : ℝ) := by
    unfold leadFit; rw [div_lt_iff₀ hp]; linarith [h.1]
  refine ⟨a, b, ?_⟩
  rw [abs_lt]
  constructor <;> linarith

theorem tungstate : (7.38 : ℝ) < 1 / (0.455 / 6.37 + 0.404 / 6.76 + 0.141 / 34.24) ∧
    1 / (0.455 / 6.37 + 0.404 / 6.76 + 0.141 / 34.24) < (7.40 : ℝ) ∧ (0.88 : ℝ) < 7.38 / 8.3 ∧ (7.40 : ℝ) / 8.3 < 0.90 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem critical : (7.32 : ℝ) < 610 / (82 + 1.24) ∧ (610 : ℝ) / (82 + 1.24) < 7.34 ∧
    (42.8 : ℝ) < 610 / (13 + 1.24) ∧ (610 : ℝ) / (13 + 1.24) < 42.9 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem heitler : (2 : ℝ) ^ 7 = 128 ∧ (1000 : ℝ) / 2 ^ 7 = 7.8125 ∧ (7.8125 : ℝ) / 2 < 7.33 ∧ ((7.33 : ℝ) < 7.8125) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem muon : (42700 : ℝ) < 206.768 ^ 2 ∧ (206.768 : ℝ) ^ 2 < 42800 ∧ (750 : ℝ) < 0.0176 * 42750 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

theorem atmosphere : (28 : ℝ) < 1030 / 36.6 ∧ (1030 : ℝ) / 36.6 < 28.2 ∧ (0.0565 : ℝ) ^ 2 < 0.03 / 9.37 ∧ (0.03 : ℝ) / 9.37 < 0.0567 ^ 2 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- 25 GeV electron, 100 MeV photon: formation length in µm (ħc = 1.97327e-7 MeV µm), and the scattering in uranium compared with 1/γ -/
theorem formation : (9.4 : ℝ) < 2 * 1.97327e-7 * (25000 / 0.511) ^ 2 / 100 ∧ (2 : ℝ) * 1.97327e-7 * (25000 / 0.511) ^ 2 / 100 < 9.5 ∧
    (2 * (0.511 / 25000) : ℝ) ^ 2 < (21 / 25000) ^ 2 * (9.4 / 3200) := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

end

end WikiPhysics.RadiationLength
