import WikiPhysics.Basic

/-!
# High-energy nuclear physics

Checks for the Hebrew article "פיזיקה גרעינית באנרגיות גבוהות" (energies in GeV, temperatures via
`k_B = 8.617333×10⁻¹¹ MeV/K`):

* fixed target: with `p² = E² − m²`, `s = (E + m)² − p² = 2m² + 2mE`; SPS (158 GeV/c per nucleon)
  gives `√s_NN` = 17.2–17.3 GeV; a symmetric collider gives `√s = 2E` (LHC Run 3: 2 × 2.68 = 5.36 TeV);
* the Lorentz factor of a Pb beam at 2.68 TeV per nucleon is about 2880;
* 2 × 208 × 3 = 1248 valence quarks;
* `300 MeV/k_B` is 3.48×10¹² K (not 3.3×10¹²);
* 10 GeV/fm³ is 1.78×10¹⁶ g/cm³ and `ε/3` is 5.3×10³⁰ bar;
* Bjorken energy density `(dE_T/dy)/(πR²τ₀)` with 2000 GeV, `R = 1.2·208^{1/3}` (7.1 fm) and 1 fm/c is
  12–13 GeV/fm³;
* the measured direct-photon inverse slope at the LHC, 297 ± 43 MeV (an axiom), corresponds to
  2.9–3.95 × 10¹² K, and the popular figure 5.5×10¹² K (474 MeV) lies outside the error bar.
-/

namespace WikiPhysics.HighEnergyNuclear

open WikiPhysics

theorem fixed_target_s (m E p : ℝ) (hp : p ^ 2 = E ^ 2 - m ^ 2) : (E + m) ^ 2 - p ^ 2 = 2 * m ^ 2 + 2 * m * E := by
  rw [hp]; ring

theorem sps_energy (E s : ℝ) (hE : E ^ 2 = 158 ^ 2 + 0.9315 ^ 2) (hE0 : 0 < E) (hs : 0 < s)
    (h : s ^ 2 = 2 * 0.9315 ^ 2 + 2 * 0.9315 * E) : 17.2 < s ∧ s < 17.3 := by
  have e1 : 158 < E := by nlinarith
  have e2 : E < 158.01 := by nlinarith
  constructor <;> nlinarith

theorem collider_s : 2 * (2.68 : ℝ) = 5.36 := by norm_num

theorem lhc_gamma : (2870 : ℝ) < 2680 / 0.9315 ∧ 2680 / 0.9315 < (2880 : ℝ) := by norm_num

theorem valence_quarks : 2 * 208 * 3 = 1248 := by norm_num

theorem T300 : (3.48e12 : ℝ) < 300 / 8.617333e-11 ∧ 300 / 8.617333e-11 < (3.49e12 : ℝ) := by norm_num

/-- 1 GeV = 1.78266192×10⁻²⁴ g; 1 fm³ = 10⁻³⁹ cm³. -/
theorem density_gcm3 : (1.78e16 : ℝ) < 10 * 1.78266192e-24 / 1e-39 ∧ 10 * 1.78266192e-24 / 1e-39 < (1.79e16 : ℝ) := by
  norm_num

/-- `ε/3` in bar: 1 GeV = 1.602176634×10⁻¹⁰ J, 1 fm³ = 10⁻⁴⁵ m³, 1 bar = 10⁵ Pa. -/
theorem pressure_bar : (5.3e30 : ℝ) < 10 / 3 * 1.602176634e-10 / 1e-45 / 1e5 ∧
    10 / 3 * 1.602176634e-10 / 1e-45 / 1e5 < (5.4e30 : ℝ) := by
  norm_num

theorem bjorken (R : ℝ) (hR1 : 7.0 < R) (hR2 : R < 7.2) :
    12 < 2000 / (Real.pi * R ^ 2 * 1) ∧ 2000 / (Real.pi * R ^ 2 * 1) < 13.2 := by
  have h1 := Real.pi_gt_d2
  have h2 := Real.pi_lt_d2
  have hR0 : 0 < R := by linarith
  have hp : 0 < Real.pi * R ^ 2 * 1 := by positivity
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith [mul_pos (by linarith : (0:ℝ) < 7.2 - R) hR0]
  · rw [div_lt_iff₀ hp]; nlinarith [mul_pos (by linarith : (0:ℝ) < R - 7.0) hR0]

/-- The radius `1.2·208^{1/3}` fm: since 5.9² ·5.9 < 208 < 5.93³. -/
theorem radius_pb : (5.9 : ℝ) ^ 3 < 208 ∧ (208 : ℝ) < 5.93 ^ 3 ∧ 1.2 * (5.9 : ℝ) = 7.08 ∧ 1.2 * (5.93 : ℝ) < 7.2 := by
  norm_num

/-- ALICE direct-photon inverse slope (MeV), Pb+Pb 2.76 TeV, 0–20 % centrality. -/
axiom T_alice : ℝ
axiom T_alice_bar : (pm 297 43).mem T_alice

theorem alice_kelvin (T : ℝ) (h : (pm 297 43).mem T) :
    2.9e12 < T / 8.617333e-11 ∧ T / 8.617333e-11 < 3.95e12 := by
  obtain ⟨h1, h2⟩ := h
  simp only [pm] at h1 h2
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith

/-- 5.5×10¹² K is 474 MeV, above the upper end (340 MeV) of the measured slope. -/
theorem press_figure_outside : (pm 297 43).hi < 5.5e12 * 8.617333e-11 := by
  simp only [pm]; norm_num

end WikiPhysics.HighEnergyNuclear
