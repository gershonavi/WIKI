import WikiPhysics.Basic

/-!
# Radiation protection (הגנה מקרינה)

Experiment (one axiom):
* `err` with `err_bar`: excess relative rate of death from solid cancer per gray in the INWORKS cohort, 0.52 with the
  published 90 % confidence interval 0.27 to 0.77 (Richardson et al., BMJ 382, e074520, 2023).
* `no_risk_outside_error_bar`: zero is outside that interval.
* `average_worker`: under a linear dose response the mean dose of 21 mGy adds between 0.5 % and 1.7 %.
  Linearity is the assumption of the study's model and of regulation; it is not proved.

Worked numbers: weighting factors, lethal dose as energy, inverse-square law, half-value layers, effective half-life,
optimisation example. The dose-rate constant of ¹³⁷Cs (0.08 mSv/h per GBq at 1 m), the half-value layer in lead and the
biological half-life are rounded handbook values; the prices in the optimisation example are invented.
-/

namespace WikiPhysics.RadiationProtectionSystem

noncomputable section

theorem lung_dose : (20 * 0.5 : ℝ) = 10 ∧ (0.12 * 10 : ℝ) = 1.2 := by norm_num

/-- 4 Gy in 70 kg; temperature rise with 3500 J/(kg K) -/
theorem lethal_energy : (4 * 70 : ℝ) = 280 ∧ (0.0011 : ℝ) < 4 / 3500 ∧ (4 / 3500 : ℝ) < (0.0012 : ℝ) := by norm_num

axiom err : ℝ
axiom err_bar : (0.27 : ℝ) ≤ err ∧ err ≤ (0.77 : ℝ)

theorem no_risk_outside_error_bar : 0 < err := by
  have := err_bar.1
  linarith

theorem average_worker : (0.005 : ℝ) < err * 0.021 ∧ err * 0.021 < (0.017 : ℝ) := by
  obtain ⟨h1, h2⟩ := err_bar
  constructor
  · have : (0.005 : ℝ) < 0.27 * 0.021 := by norm_num
    linarith
  · have : (0.77 : ℝ) * 0.021 < 0.017 := by norm_num
    linarith

theorem central_value : (0.0109 : ℝ) < 0.52 * 0.021 ∧ (0.52 * 0.021 : ℝ) < (0.0110 : ℝ) := by norm_num

/-- point source: the dose rate times `r²` is constant -/
theorem inverse_square (S r₁ r₂ : ℝ) (h1 : r₁ ≠ 0) (h2 : r₂ ≠ 0) :
    S / r₂ ^ 2 = S / r₁ ^ 2 * (r₁ / r₂) ^ 2 := by
  field_simp

theorem caesium : (0.08 / 0.01 ^ 2 : ℝ) = 800 ∧ (0.88 : ℝ) < 0.08 / 0.3 ^ 2 ∧ (0.08 / 0.3 ^ 2 : ℝ) < (0.9 : ℝ) ∧
    (0.08 / 2 ^ 2 * 2 : ℝ) = 0.04 ∧ (0.04 * 500 : ℝ) = 20 := by norm_num

theorem ten_layers : ((1 / 2) ^ 10 : ℝ) = 1 / 1024 := by norm_num

/-- effective half-life in days, 30.1 years and 110 days -/
theorem effective_half_life : (108.8 : ℝ) < 1 / (1 / (30.1 * 365.25) + 1 / 110) ∧
    1 / (1 / (30.1 * 365.25) + 1 / 110) < (109 : ℝ) := by norm_num

/-- savings of successive halving layers at 500 per mSv, cost 3000 each -/
theorem optimisation : (3000 : ℝ) < 500 * (40 / 2) ∧ (3000 : ℝ) < 500 * (40 / 4) ∧ (500 * (40 / 8) : ℝ) < 3000 := by
  norm_num

theorem limits : (5 * 20 : ℝ) = 100 ∧ (1 : ℝ) < 2.4 := by norm_num

end

end WikiPhysics.RadiationProtectionSystem
