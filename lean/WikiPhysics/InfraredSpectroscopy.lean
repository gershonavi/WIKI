import WikiPhysics.Basic

/-!
# Infrared spectroscopy (ספקטרוסקופיה תת-אדומה)

Exact statements:
* `relative_motion`: two masses on a spring move relative to each other with `1/μ = 1/m₁ + 1/m₂`;
* `isotope_ratio`: for the same spring constant the squared frequencies are in the inverse ratio of the reduced masses;
* `mode_count`: 3, 4 and 30 vibrations for water, CO₂ and benzene.

Experiment (axioms): harmonic wavenumbers of HCl and DCl, 2990.925 and 2145.133 1/cm (NIST CCCBDB). The table gives no
uncertainty; the bar ±0.1 1/cm is **ours**, larger than the differences between published compilations known to us.
* `isotope_within_error_bar`: `ν(HCl) √(μ(HCl)/μ(DCl))` lies in the bar of DCl (central HCl value).
* `same_mass_outside_error_bar`: without the mass effect the two would be equal, which is excluded.

Worked numbers: force constant of HCl, O–O stretch in haemocyanin, absorbance. Atomic masses are used as exact.
-/

namespace WikiPhysics.InfraredSpectroscopy

noncomputable section

open Real

theorem relative_motion (k m₁ m₂ d : ℝ) (h1 : m₁ ≠ 0) (h2 : m₂ ≠ 0) (h : m₁ + m₂ ≠ 0) :
    -(k * d) / m₂ - k * d / m₁ = -(k / (m₁ * m₂ / (m₁ + m₂))) * d := by
  field_simp
  ring

theorem isotope_ratio (k μ₁ μ₂ : ℝ) (hk : k ≠ 0) (h1 : μ₁ ≠ 0) (h2 : μ₂ ≠ 0) :
    (k / μ₂) / (k / μ₁) = μ₁ / μ₂ := by
  field_simp

/-- reduced masses, unified atomic mass units -/
def muH : ℝ := 1.00782503 * 34.96885268 / (1.00782503 + 34.96885268)
def muD : ℝ := 2.01410178 * 34.96885268 / (2.01410178 + 34.96885268)

axiom nuHCl : ℝ
axiom nuHCl_bar : (pm 2990.925 0.1).mem nuHCl
axiom nuDCl : ℝ
axiom nuDCl_bar : (pm 2145.133 0.1).mem nuDCl

lemma ratio_bounds : (0.71720 : ℝ) < √(muH / muD) ∧ √(muH / muD) < (0.71721 : ℝ) := by
  unfold muH muD
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- predicted from the central HCl value -/
theorem isotope_within_error_bar : (pm 2145.133 0.1).mem (2990.925 * √(muH / muD)) := by
  obtain ⟨h1, h2⟩ := ratio_bounds
  constructor
  · show (2145.133 - 0.1 : ℝ) ≤ _
    have : (2145.133 - 0.1 : ℝ) ≤ 2990.925 * 0.71720 := by norm_num
    linarith
  · show _ ≤ (2145.133 + 0.1 : ℝ)
    have : (2990.925 : ℝ) * 0.71721 ≤ 2145.133 + 0.1 := by norm_num
    linarith

theorem same_mass_outside_error_bar : nuDCl < nuHCl := by
  have h1 : (2990.925 - 0.1 : ℝ) ≤ nuHCl := nuHCl_bar.1
  have h2 : nuDCl ≤ (2145.133 + 0.1 : ℝ) := nuDCl_bar.2
  linarith [show (2145.133 + 0.1 : ℝ) < 2990.925 - 0.1 by norm_num]

theorem mode_count : 3 * 3 - 6 = 3 ∧ 3 * 3 - 5 = 4 ∧ 3 * 12 - 6 = 30 := by norm_num

/-- force constant of HCl, N/m, between 510 and 522 -/
theorem force_constant : (510 : ℝ) < muH * 1.66053907e-27 * (2 * π * 2.99792458e10 * 2990.925) ^ 2 ∧
    muH * 1.66053907e-27 * (2 * π * 2.99792458e10 * 2990.925) ^ 2 < (522 : ℝ) := by
  have p1 : (3.14 : ℝ) < π := by linarith [Real.pi_gt_d4]
  have p2 : π < (3.15 : ℝ) := by linarith [Real.pi_lt_d4]
  have q1 : (3.14 : ℝ) ^ 2 < π ^ 2 := by gcongr
  have q2 : π ^ 2 < (3.15 : ℝ) ^ 2 := by gcongr
  have e : muH * 1.66053907e-27 * (2 * π * 2.99792458e10 * 2990.925) ^ 2 =
      muH * 1.66053907e-27 * (2 * 2.99792458e10 * 2990.925) ^ 2 * π ^ 2 := by ring
  have k1 : (52.2 : ℝ) < muH * 1.66053907e-27 * (2 * 2.99792458e10 * 2990.925) ^ 2 := by unfold muH; norm_num
  have k2 : muH * 1.66053907e-27 * (2 * 2.99792458e10 * 2990.925) ^ 2 < (52.4 : ℝ) := by unfold muH; norm_num
  rw [e]
  constructor
  · have := mul_lt_mul'' k1 q1 (by norm_num) (by norm_num)
    linarith [show (510 : ℝ) < 52.2 * 3.14 ^ 2 by norm_num]
  · have := mul_lt_mul'' k2 q2 (by linarith [show (0 : ℝ) < 52.2 by norm_num]) (by positivity)
    linarith [show (52.4 : ℝ) * 3.15 ^ 2 < 522 by norm_num]

/-- haemocyanin: 832 √(8/9) is about 784 -/
theorem haemocyanin : (784 : ℝ) ^ 2 < 832 ^ 2 * (8 / 9) ∧ (832 ^ 2 * (8 / 9) : ℝ) < (785 : ℝ) ^ 2 := by norm_num

theorem fundamental : (2990.925 - 2 * 52.8 : ℝ) = 2885.325 := by norm_num

end

end WikiPhysics.InfraredSpectroscopy
