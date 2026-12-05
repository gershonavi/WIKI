import WikiPhysics.Basic

/-!
# Nuclear isomer (איזומר גרעיני)

* Selection rules: a photon of multipolarity L connects J_i and J_f only if |J_i − J_f| ≤ L;
  EL changes parity by (−1)^L, ML by (−1)^(L+1).
  Ba-137m: 11/2⁻ → 3/2⁺ needs L ≥ 4 with a parity change ⇒ lowest is M4.
* Weisskopf estimate, M4: λ = 4.5·10⁻⁶ A² E⁹ s⁻¹ (E in MeV). Ba-137m, E = 0.6617 MeV:
  λ_W ≈ 2.05·10⁻³ s⁻¹. Measured t½ = 153.1 ± 0.1 s (2.552 min), internal-conversion coefficient
  α ≈ 0.1124, so the gamma partial rate λ_γ = ln 2/(t½(1 + α)) ≈ 4.07·10⁻³ s⁻¹: within the usual
  factor-3 band of the Weisskopf estimate. An E2 assignment (λ ≳ 7.3·10⁷·137·E⁵ ≈ 1.3·10⁹ s⁻¹, using
  137^{4/3} > 137) is excluded by 11 orders of magnitude.
* Th-229m: transition frequency 2 020 407 384 335 kHz (2024); λ = c/f ≈ 148.382 nm, E = hf ≈ 8.3557 eV,
  below thorium's second ionisation energy 11.5 eV (so ions cannot decay by internal conversion).
  Ion half-life 1740 ± 50 s vs. neutral 7 ± 1 μs: conversion speeds the decay by 2.1–3.0 ·10⁸.
-/

namespace WikiPhysics.NuclearIsomer

open Real

theorem ba137_min_multipolarity : (11 / 2 : ℚ) - 3 / 2 = 4 := by norm_num

def weisskopfM4 : ℝ := 4.5e-6 * 137 ^ 2 * 0.6617 ^ 9

theorem weisskopf_value : 2.0e-3 < weisskopfM4 ∧ weisskopfM4 < 2.1e-3 := by
  unfold weisskopfM4; constructor <;> norm_num

axiom t_half : ℝ
axiom t_half_bar : (pm 153.1 0.1).mem t_half

theorem m4_within_error_bar (T : ℝ) (hT : (pm 153.1 0.1).mem T) :
    weisskopfM4 / 3 < Real.log 2 / (T * 1.1124) ∧ Real.log 2 / (T * 1.1124) < 3 * weisskopfM4 := by
  obtain ⟨h1, h2⟩ := hT
  norm_num at h1 h2
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  have w := weisskopf_value
  have hpos : 0 < T * 1.1124 := by nlinarith
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

theorem e2_excluded (T : ℝ) (hT : (pm 153.1 0.1).mem T) :
    Real.log 2 / (T * 1.1124) < (7.3e7 * 137 * 0.6617 ^ 5) / 3 := by
  obtain ⟨h1, _⟩ := hT
  norm_num at h1
  have l2 := Real.log_two_lt_d9
  have hpos : 0 < T * 1.1124 := by nlinarith
  rw [div_lt_iff₀ hpos]; nlinarith

/-! ## Thorium-229m -/

theorem th229_wavelength :
    148.382e-9 < c / 2020407384335e3 ∧ c / 2020407384335e3 < 148.383e-9 := by
  unfold c; constructor <;> norm_num

theorem th229_energy :
    8.3557 < h * 2020407384335e3 / e ∧ h * 2020407384335e3 / e < 8.3558 := by
  unfold h e; constructor <;> norm_num

theorem below_second_ionisation : h * 2020407384335e3 / e < 11.5 := by
  have := th229_energy; linarith [this.2]

theorem conversion_speedup (ti tn : ℝ) (h1 : 1690 ≤ ti) (h2 : ti ≤ 1790) (h3 : 6e-6 ≤ tn) (h4 : tn ≤ 8e-6) :
    2.1e8 < ti / tn ∧ ti / tn < 3.0e8 := by
  have hn : 0 < tn := by linarith
  constructor
  · rw [lt_div_iff₀ hn]; nlinarith
  · rw [div_lt_iff₀ hn]; nlinarith

end WikiPhysics.NuclearIsomer
