import WikiPhysics.Basic

/-!
# Quark model (מודל הקווארקים)

* **Charges.** u = +2/3, d = −1/3, s = −1/3: proton uud = 1, neutron udd = 0, Δ⁺⁺ uuu = 2, Ω⁻ sss = −1, Σ⁺ uus = 1.
* **Counting multiplets.** 3 × 3 = 8 + 1; 3³ = 10 + 8 + 8 + 1; 6³ = 56 + 70 + 70 + 20; 56 = 4·10 + 2·8.
* **Gell-Mann–Okubo (octet).** (m_N + m_Ξ)/2 = 1128.6 MeV vs (3m_Λ + m_Σ)/4 between 1135.0 and 1135.1 MeV: 0.6 %.
* **Magnetic moments.** SU(6) predicts μ_p/μ_n = −3/2. Measured (CODATA): −1.45989804 ± 0.00000035.
  The prediction is within 3 % but, at this precision, excluded — the model is an approximation.
* **Experimental axiom.** Neutron charge q_n = (−0.4 ± 1.1)·10⁻²¹ e (Baumann et al. 1988).
  The quark-model value q_u + 2q_d = 0 lies inside; a model with quark charges ±1/3 (udd = −1/3) is excluded.
-/

namespace WikiPhysics.QuarkModel

def qu : ℚ := 2 / 3
def qd : ℚ := -1 / 3
def qs : ℚ := -1 / 3

theorem charges : qu + qu + qd = 1 ∧ qu + qd + qd = 0 ∧ qu + qu + qu = 2 ∧ qs + qs + qs = -1 ∧ qu + qu + qs = 1 := by
  unfold qu qd qs; norm_num

theorem counting : 3 * 3 = 8 + 1 ∧ 3 ^ 3 = 10 + 8 + 8 + 1 ∧ 6 ^ 3 = 56 + 70 + 70 + 20 ∧ 56 = 4 * 10 + 2 * 8 := by
  norm_num

theorem gmo_octet : (938.92 + 1318.28 : ℝ) / 2 = 1128.6 ∧
    (1135.0 : ℝ) < (3 * 1115.683 + 1193.15) / 4 ∧ (3 * 1115.683 + 1193.15 : ℝ) / 4 < 1135.1 ∧
    ((3 * 1115.683 + 1193.15) / 4 - (938.92 + 1318.28) / 2) / 1128.6 < (0.006 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- CODATA μ_p/μ_n. -/
axiom moment_ratio : ℝ
axiom moment_ratio_measured : (pm (-1.45989804) 0.00000035).mem moment_ratio

theorem su6_within_3pct : |(-3 / 2 : ℝ) - (-1.45989804)| / 1.45989804 < 0.03 := by
  have h : (-3 / 2 : ℝ) - (-1.45989804) < 0 := by norm_num
  rw [abs_of_neg h]; norm_num

theorem su6_exact_excluded : ¬ (pm (-1.45989804) 0.00000035).mem (-3 / 2) := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

/-- Baumann et al. 1988, units of 10⁻²¹ e. -/
axiom q_neutron : ℝ
axiom q_neutron_measured : (pm (-0.4) 1.1).mem q_neutron

theorem quark_charges_within_error_bar : (pm (-0.4) 1.1).mem ((2 / 3 : ℝ) + (-1 / 3) + (-1 / 3)) := by
  constructor <;> norm_num

/-- Quark charges ±1/3 would give the neutron (udd) charge −1/3 e = −3.3·10²⁰ in units of 10⁻²¹ e. -/
theorem third_charges_excluded : ¬ (pm (-0.4) 1.1).mem ((-1 / 3 : ℝ) * 1e21) := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

end WikiPhysics.QuarkModel
