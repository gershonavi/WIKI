import Mathlib

/-!
# Magnetricity: magnetic monopoles in spin ice

Theory (dumbbell model, Castelnovo-Moessner-Sondhi 2008): Q = 2 μ / a_d.
For Dy2Ti2O7, μ = 10 μ_B and a_d = 4.34 Å, so Q = 4.61 μ_B/Å.

Experimental axiom: Bramwell et al. (Nature 2009) report Q ≈ 5 μ_B/Å from the
second Wien effect. The bar used here, [4, 6] μ_B/Å, is OUR bar around the
reported value, chosen to reflect the stated approximate agreement;
it is not the paper's quoted uncertainty.
-/

namespace WikiPhysics.Magnetricity

noncomputable section

/-- monopole charge in units of μ_B per Ångström -/
def Q (mu_in_muB ad_in_A : ℝ) : ℝ := 2 * mu_in_muB / ad_in_A

/-- the charge of a 3-in-1-out site: three +q_m and one -q_m -/
theorem three_in_one_out (qm : ℝ) : qm + qm + qm - qm = 2 * qm := by ring

/-- the ice rule (2-in-2-out) is charge neutrality -/
theorem two_in_two_out (qm : ℝ) : qm + qm - qm - qm = 0 := by ring

theorem Q_Dy : 4.60 < Q 10 4.34 ∧ Q 10 4.34 < 4.62 := by
  unfold Q; constructor <;> norm_num

/-- measured magnetic charge (Bramwell et al. 2009), our bar -/
axiom Q_measured : ℝ
axiom Q_measured_bar : 4 ≤ Q_measured ∧ Q_measured ≤ 6

theorem Q_within_error_bar : 4 ≤ Q 10 4.34 ∧ Q 10 4.34 ≤ 6 := by
  obtain ⟨h1, h2⟩ := Q_Dy
  constructor <;> linarith

/-- SI: Q = 2 μ / a_d in A·m, and the Dirac charge h/(μ0 e) -/
def muB : ℝ := 9.2740100783e-24
def h : ℝ := 6.62607015e-34
def e : ℝ := 1.602176634e-19

theorem Q_SI : 4.27e-13 < 2 * (10 * muB) / 4.34e-10 ∧ 2 * (10 * muB) / 4.34e-10 < 4.28e-13 := by
  unfold muB; constructor <;> norm_num

/-- the spin-ice monopole is about 1/7700 of a Dirac monopole
(μ0 taken as 4π·1e-7 with π between 3.1415 and 3.1416) -/
theorem ratio_to_Dirac :
    1.29e-4 < (2 * (10 * muB) / 4.34e-10) / (h / (4 * Real.pi * 1e-7 * e)) ∧
    (2 * (10 * muB) / 4.34e-10) / (h / (4 * Real.pi * 1e-7 * e)) < 1.31e-4 := by
  have hp1 := Real.pi_gt_d4
  have hp2 := Real.pi_lt_d4
  have hpos : 0 < Real.pi := Real.pi_pos
  unfold muB h e
  rw [div_div_eq_mul_div]
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith

/-- Onsager series through b^3 at b = 0.227 -/
theorem wien_example : 1.244 < 1 + (0.227 : ℝ) + 0.227 ^ 2 / 3 + 0.227 ^ 3 / 18 ∧
    1 + (0.227 : ℝ) + 0.227 ^ 2 / 3 + 0.227 ^ 3 / 18 < 1.246 := by
  constructor <;> norm_num

end

end WikiPhysics.Magnetricity
