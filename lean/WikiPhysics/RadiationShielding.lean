import WikiPhysics.Basic

/-!
# Radiation shielding (מיגון קרינה)

Checks of the derivations and worked numbers in the article.

Exact statements:
* `hvl_halves`, `tvl_tenth`: a thickness `ln 2/μ` transmits exactly 1/2 and `ln 10/μ`
  exactly 1/10 of a narrow beam.
* `head_on_momentum`, `head_on_energy`: in a head-on elastic collision of a neutron
  (mass 1, speed `v`) with a nucleus of mass `A` at rest, the final speeds
  `v' = v(1 - A)/(1 + A)` and `V = 2v/(1 + A)` conserve momentum and kinetic energy;
  `alpha_from_head_on`: the energy ratio is `((A - 1)/(A + 1))²`.
* `antiderivative_log`: `d/du (u - u ln u) = -ln u`, the integral behind the mean
  logarithmic energy decrement; `xi_formula`: `(1 - α + α ln α)/(1 - α) = 1 + α ln α/(1 - α)`.

Numbers:
* `inverse_square`: `100/9 ∈ (11.1, 11.2)`, and with a factor 10 and 8 hours, `≈ 8.9`;
* `mass_thickness`: 10 cm lead = 113.5 g/cm², 50 cm concrete = 115 g/cm²;
* `mu_cs_lead`, `hvl_cs_lead`: `μ = 0.110·11.35 = 1.2485 cm⁻¹` and `ln 2/μ ∈ (0.555, 0.556)` cm;
  `mux_5cm`: `μ·5 ∈ (6.24, 6.25)`;
* `hvl_co_lead`, `hvl_co_concrete`: `ln 2/(0.059·11.35) ∈ (1.035, 1.036)` cm and
  `ln 2/(0.057·2.3) ∈ (5.28, 5.29)` cm;
* `alpha_values`: `α = 1/9` (A = 2), `121/169` (A = 12), `(206/208)² ∈ (0.980, 0.981)`;
* `collisions_carbon`, `collisions_lead`: `18.2/0.158 ∈ (115, 116)`, `18.2/0.0096 ∈ (1895, 1896)`;
* `beta_ranges`: `0.79/1.18 ∈ (0.669, 0.670)` cm and `0.79/2.7 ∈ (0.292, 0.293)` cm;
* `brems_fraction`: `3.5·10⁻⁴·82·1.71 ∈ (0.049, 0.050)` and `3.5·10⁻⁴·6.5·1.71 ∈ (0.0038, 0.0039)`;
* `boron_sigma`, `boron_mfp`: `Σ ∈ (2.02, 2.03) cm⁻¹`, `1/Σ ∈ (0.49, 0.50) cm`.

No experimental axiom. The attenuation coefficients (`μ/ρ` for lead and concrete), the
B-10 cross section (3840 b), the Katz–Penfold and bremsstrahlung formulas are quoted
from memory as round inputs; the article states them as approximate. Not checked here:
`ln(8·10⁷) = 18.2`, `ξ` for deuterium and carbon (they need `ln 9`, `ln 0.716`), the
Katz–Penfold power, and the exponentials `e^{-6.24}`, `e^{-4.05}`.
-/

namespace WikiPhysics.RadiationShielding

noncomputable section

theorem hvl_halves (μ : ℝ) (hμ : 0 < μ) : Real.exp (-μ * (Real.log 2 / μ)) = 1 / 2 := by
  have h0 : μ ≠ 0 := hμ.ne'
  have : -μ * (Real.log 2 / μ) = -Real.log 2 := by field_simp
  rw [this, Real.exp_neg, Real.exp_log (by norm_num)]; norm_num

theorem tvl_tenth (μ : ℝ) (hμ : 0 < μ) : Real.exp (-μ * (Real.log 10 / μ)) = 1 / 10 := by
  have h0 : μ ≠ 0 := hμ.ne'
  have : -μ * (Real.log 10 / μ) = -Real.log 10 := by field_simp
  rw [this, Real.exp_neg, Real.exp_log (by norm_num)]; norm_num

theorem head_on_momentum (v A : ℝ) (hA : 0 < A) :
    v * (1 - A) / (1 + A) + A * (2 * v / (1 + A)) = v := by
  have : (1 + A) ≠ 0 := by linarith
  first | (field_simp; ring) | field_simp

theorem head_on_energy (v A : ℝ) (hA : 0 < A) :
    (v * (1 - A) / (1 + A)) ^ 2 + A * (2 * v / (1 + A)) ^ 2 = v ^ 2 := by
  have : (1 + A) ≠ 0 := by linarith
  first | (field_simp; ring) | field_simp

theorem alpha_from_head_on (v A : ℝ) (hA : 0 < A) :
    (v * (1 - A) / (1 + A)) ^ 2 = ((A - 1) / (A + 1)) ^ 2 * v ^ 2 := by
  have h1 : (1 + A) ≠ 0 := by linarith
  have h2 : (A + 1) ≠ 0 := by linarith
  first | (field_simp; ring) | field_simp

theorem antiderivative_log (u : ℝ) (hu : 0 < u) :
    HasDerivAt (fun u => u - u * Real.log u) (-Real.log u) u := by
  have h1 := hasDerivAt_id u
  have h2 := (hasDerivAt_id u).mul (Real.hasDerivAt_log hu.ne')
  have h3 := h1.sub h2
  exact h3.congr_deriv (by rw [show id u * u⁻¹ = (1 : ℝ) from by simp [hu.ne']]; ring)

theorem xi_formula (α : ℝ) (h : α < 1) :
    (1 - α + α * Real.log α) / (1 - α) = 1 + α * Real.log α / (1 - α) := by
  have : (1 - α) ≠ 0 := by linarith
  rw [add_div, div_self this]

/-! ## Numbers -/

theorem inverse_square :
    11.1 < (100 : ℝ) / 9 ∧ (100 : ℝ) / 9 < 11.2 ∧
    8.8 < (100 : ℝ) / 9 / 10 * 8 ∧ (100 : ℝ) / 9 / 10 * 8 < 8.9 := by
  norm_num

theorem mass_thickness : (11.35 : ℝ) * 10 = 113.5 ∧ (2.3 : ℝ) * 50 = 115 := by norm_num

theorem mu_cs_lead : (0.110 : ℝ) * 11.35 = 1.2485 := by norm_num

theorem hvl_cs_lead : 0.555 < Real.log 2 / 1.2485 ∧ Real.log 2 / 1.2485 < 0.556 := by
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith

theorem mux_5cm : 6.24 < (1.2485 : ℝ) * 5 ∧ (1.2485 : ℝ) * 5 < 6.25 := by norm_num

theorem hvl_co_lead :
    1.035 < Real.log 2 / (0.059 * 11.35) ∧ Real.log 2 / (0.059 * 11.35) < 1.036 := by
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num; linarith
  · rw [div_lt_iff₀ (by norm_num)]; norm_num; linarith

theorem hvl_co_concrete :
    5.28 < Real.log 2 / (0.057 * 2.3) ∧ Real.log 2 / (0.057 * 2.3) < 5.29 := by
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num; linarith
  · rw [div_lt_iff₀ (by norm_num)]; norm_num; linarith

theorem alpha_values :
    ((2 : ℝ) - 1) ^ 2 / (2 + 1) ^ 2 = 1 / 9 ∧
    ((12 : ℝ) - 1) ^ 2 / (12 + 1) ^ 2 = 121 / 169 ∧
    0.980 < ((206 : ℝ) / 208) ^ 2 ∧ ((206 : ℝ) / 208) ^ 2 < 0.981 := by
  norm_num

theorem collisions_carbon : 115 < (18.2 : ℝ) / 0.158 ∧ (18.2 : ℝ) / 0.158 < 116 := by norm_num
theorem collisions_lead : 1895 < (18.2 : ℝ) / 0.0096 ∧ (18.2 : ℝ) / 0.0096 < 1896 := by norm_num

theorem beta_ranges :
    0.669 < (0.79 : ℝ) / 1.18 ∧ (0.79 : ℝ) / 1.18 < 0.670 ∧
    0.292 < (0.79 : ℝ) / 2.7 ∧ (0.79 : ℝ) / 2.7 < 0.293 := by norm_num

theorem brems_fraction :
    0.049 < (3.5e-4 : ℝ) * 82 * 1.71 ∧ (3.5e-4 : ℝ) * 82 * 1.71 < 0.050 ∧
    0.0038 < (3.5e-4 : ℝ) * 6.5 * 1.71 ∧ (3.5e-4 : ℝ) * 6.5 * 1.71 < 0.0039 := by norm_num

def nB10 : ℝ := 0.199 * (0.05 * 0.95 / 10.81 * 6.022e23)
def SigmaB : ℝ := nB10 * (3840e-24)

theorem boron_sigma : 2.02 < SigmaB ∧ SigmaB < 2.03 := by
  unfold SigmaB nB10; constructor <;> norm_num

theorem boron_mfp : 0.49 < 1 / SigmaB ∧ 1 / SigmaB < 0.50 := by
  obtain ⟨h1, h2⟩ := boron_sigma
  have hp : 0 < SigmaB := by linarith
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

end

end WikiPhysics.RadiationShielding
