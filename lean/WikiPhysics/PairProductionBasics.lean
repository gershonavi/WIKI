import Mathlib

/-!
# Pair production — יצירת זוג

Energies in MeV unless stated, c = 1.

* `not_in_vacuum`: E₁ + E₂ = p₁ + p₂ (a photon, collinear case, which is the most favourable one) is impossible when
  E_i² = p_i² + m² with m > 0 and E_i > 0.
* `threshold`: (E + M)² − E² = (M + 2m)² gives E = 2m(1 + m/M); on an electron 4m; `proton_threshold`.
* `double_escape_within_error_bar`: 2614.511 − 2·510.999 keV agrees with the measured double-escape peak
  (axiom: 1592.5 keV, OUR bar ±0.3 keV) within 0.4 keV.
* `heavier_positron_excluded`: a positron 0.5 % heavier than the electron would miss the peak.
* `missing_momentum`, `lead`, `gamma_gamma`, `shower`: the remaining numbers.
* `two_photon_threshold`: 4E₁E₂ ≥ (2m)² is the same as E₁E₂ ≥ m²; `tev_photon`: 0.26 eV for 1 TeV.
* `cloud_chamber`: radius 8.2 cm at 0.1 T; `seven_ninths`: (28/9)/4 = 7/9; `muon_pair`: 211 MeV near lead.
-/

namespace WikiPhysics.PairProductionBasics

noncomputable section

theorem momentum_lt_energy (E p m : ℝ) (hE : 0 < E) (hm : 0 < m) (h : E ^ 2 = p ^ 2 + m ^ 2) : p < E := by
  have h1 : p ^ 2 < E ^ 2 := by nlinarith [mul_pos hm hm]
  by_contra hc
  push_neg at hc
  have h2 : E ^ 2 ≤ p ^ 2 := pow_le_pow_left₀ hE.le hc 2
  linarith

theorem not_in_vacuum (E₁ E₂ p₁ p₂ m : ℝ) (h1 : 0 < E₁) (h2 : 0 < E₂) (hm : 0 < m)
    (e1 : E₁ ^ 2 = p₁ ^ 2 + m ^ 2) (e2 : E₂ ^ 2 = p₂ ^ 2 + m ^ 2) : E₁ + E₂ ≠ p₁ + p₂ := by
  have a := momentum_lt_energy E₁ p₁ m h1 hm e1
  have b := momentum_lt_energy E₂ p₂ m h2 hm e2
  intro h
  linarith

theorem threshold (E M m : ℝ) (hM : 0 < M) (h : (E + M) ^ 2 - E ^ 2 = (M + 2 * m) ^ 2) :
    E = 2 * m * (1 + m / M) := by
  have hM' : M ≠ 0 := hM.ne'
  have h2 : M * E = M * (2 * m * (1 + m / M)) := by
    have e : M * (2 * m * (1 + m / M)) = 2 * m * M + 2 * m ^ 2 * (M * (1 / M)) := by ring
    rw [e, mul_one_div_cancel hM']
    linarith
  exact mul_left_cancel₀ hM' h2

theorem on_electron (m : ℝ) (hm : m ≠ 0) : 2 * m * (1 + m / m) = 4 * m := by
  rw [div_self hm]; ring

/-- p + p → p + p + p + p̄ on a proton at rest: s = 2M² + 2M(T + M) = (4M)² gives T = 6M -/
theorem proton_threshold (M T : ℝ) (hM : 0 < M) (h : 2 * M ^ 2 + 2 * M * (T + M) = (4 * M) ^ 2) : T = 6 * M := by
  have h2 : (2 * M) * T = (2 * M) * (6 * M) := by linarith
  exact mul_left_cancel₀ (by positivity) h2

theorem electron_threshold : (1.0219 : ℝ) < 2 * 0.51099895 ∧ 2 * (0.51099895 : ℝ) < 1.0221 ∧
    (5.62 : ℝ) < 6 * 0.93827 ∧ 6 * (0.93827 : ℝ) < 5.64 := by norm_num

/-- double-escape peak of the 2614.5 keV line, keV -/
axiom doubleEscape : ℝ
axiom doubleEscape_bar : |doubleEscape - 1592.5| ≤ 0.3

theorem double_escape_within_error_bar : |(2614.511 - 2 * 510.99895) - doubleEscape| ≤ 0.4 := by
  have h := abs_le.mp doubleEscape_bar
  rw [abs_le]
  constructor <;> linarith [h.1, h.2]

/-- escape of two photons, if the positron were 0.5 % heavier: the pair would cost 510.999·(1 + 1.005) keV -/
theorem heavier_positron_excluded :
    2 < |(2614.511 - 510.99895 * (1 + 1.005)) - doubleEscape| := by
  have h := abs_le.mp doubleEscape_bar
  rw [lt_abs]
  right
  linarith [h.1]

theorem missing_momentum : (4.89 / 2 : ℝ) ^ 2 < 2.5 ^ 2 - 0.511 ^ 2 ∧ (2.5 : ℝ) ^ 2 - 0.511 ^ 2 < (4.90 / 2) ^ 2 := by
  norm_num

/-- mean free path in lead, cm, with ln(183/82^{1/3}) entered as 3.74 -/
theorem lead :
    (0.66 : ℝ) < 1 / (3.30e22 * (28 / 9 * 5.79e-28 * 82 ^ 2 * 3.74)) ∧
      1 / (3.30e22 * (28 / 9 * 5.79e-28 * 82 ^ 2 * 3.74)) < (0.68 : ℝ) := by
  constructor <;> norm_num

theorem gamma_gamma : (4.1e14 : ℝ) < (0.511e6) ^ 2 / 6.34e-4 ∧ ((0.511e6 : ℝ)) ^ 2 / 6.34e-4 < 4.2e14 := by
  constructor <;> norm_num

theorem shower : (2 : ℝ) ^ 13 < 1e6 / 85 ∧ (1e6 : ℝ) / 85 < 2 ^ 14 := by norm_num

theorem two_photon_threshold (E₁ E₂ m : ℝ) :
    (E₁ + E₂) ^ 2 - (E₁ - E₂) ^ 2 = 4 * (E₁ * E₂) ∧ ((2 * m) ^ 2 ≤ 4 * (E₁ * E₂) ↔ m ^ 2 ≤ E₁ * E₂) := by
  refine ⟨by ring, ?_⟩
  constructor <;> intro h <;> nlinarith

theorem tev_photon : (0.26 : ℝ) < 0.511e6 ^ 2 / 1e12 ∧ (0.511e6 : ℝ) ^ 2 / 1e12 < 0.262 := by constructor <;> norm_num

theorem cloud_chamber : (2.447 : ℝ) ^ 2 < 2.5 ^ 2 - 0.511 ^ 2 ∧ (2.5 : ℝ) ^ 2 - 0.511 ^ 2 < 2.448 ^ 2 ∧
    (0.081 : ℝ) < 0.002447 / (0.3 * 0.1) ∧ (0.002447 : ℝ) / (0.3 * 0.1) < 0.082 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem seven_ninths : (28 / 9 : ℚ) / 4 = 7 / 9 := by norm_num

theorem muon_pair : (211.4 : ℝ) < 2 * 105.658 * (1 + 105.658 / 193700) ∧
    (2 : ℝ) * 105.658 * (1 + 105.658 / 193700) < 211.5 := by constructor <;> norm_num

end

end WikiPhysics.PairProductionBasics
