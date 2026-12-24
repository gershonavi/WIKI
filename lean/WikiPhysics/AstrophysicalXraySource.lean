import WikiPhysics.Basic

/-!
# Astrophysical X-ray sources — the Eddington luminosity

* Experimental axiom: Thomson cross-section σ_T = (6.6524587321 ± 0.0000000060) × 10⁻²⁹ m²
  (CODATA 2018).
* Taken as exact: GM☉ = 1.32712440018 × 10²⁰ m³ s⁻² (IAU nominal), m_p = 1.67262192369 × 10⁻²⁷ kg,
  c = 299 792 458 m/s.
* Theory: L_Edd = 4π G M m_p c / σ_T. Propagated: for M = 1 M☉, L_Edd ∈ [1.2570, 1.2571] × 10³¹ W
  (the π bounds dominate the width; the σ_T bar is tiny). This is propagation only.
* Comparisons (consistency/exclusion, distances of the sources not modelled):
  - the peak luminosity 3 × 10³³ W of NGC 1313 X-1 exceeds L_Edd for 20 M☉ (≈ 2.5 × 10³² W),
    so a sub-Eddington 20 M☉ accretor is excluded;
  - Sco X-1 at 2.3 × 10³¹ W is above L_Edd for a 1.4 M☉ neutron star (≈ 1.76 × 10³¹ W), i.e.
    it radiates near or slightly above its Eddington limit.
-/

namespace WikiPhysics.AstrophysicalXraySource

def thomson : Bar := ⟨6.6524587321e-29 - 0.0000000060e-29, 6.6524587321e-29 + 0.0000000060e-29⟩

axiom σT : ℝ
axiom σT_measured : thomson.mem σT

/-- 4 GM☉ m_p c (exact inputs). -/
def K : ℝ := 4 * 1.32712440018e20 * 1.67262192369e-27 * 299792458

noncomputable def LEdd (m s : ℝ) : ℝ := m * (Real.pi * K / s)

theorem LEdd_solar_within (s : ℝ) (hs : thomson.mem s) :
    (1.2570e31 : ℝ) ≤ LEdd 1 s ∧ LEdd 1 s ≤ (1.2571e31 : ℝ) := by
  obtain ⟨h1, h2⟩ := hs
  have h1' : (6.6524587321e-29 - 0.0000000060e-29 : ℝ) ≤ s := h1
  have h2' : s ≤ (6.6524587321e-29 + 0.0000000060e-29 : ℝ) := h2
  have hp1 := Real.pi_gt_d4
  have hp2 := Real.pi_lt_d4
  have hpos : (0 : ℝ) < s := by linarith
  unfold LEdd K
  rw [one_mul]
  constructor
  · rw [le_div_iff₀ hpos]; nlinarith
  · rw [div_le_iff₀ hpos]; nlinarith

theorem ngc1313_x1_super_eddington (s : ℝ) (hs : thomson.mem s) : LEdd 20 s < 3e33 := by
  have h := (LEdd_solar_within s hs).2
  have e : LEdd 20 s = 20 * LEdd 1 s := by unfold LEdd; ring
  rw [e]; linarith

theorem scoX1_above_eddington (s : ℝ) (hs : thomson.mem s) : LEdd 1.4 s < 2.3e31 := by
  have h := (LEdd_solar_within s hs).2
  have e : LEdd 1.4 s = 1.4 * LEdd 1 s := by unfold LEdd; ring
  rw [e]; linarith

/-- SS 433: transverse Doppler shift z = γ − 1 for β = 0.26: γ² = 1/(1 − 0.0676), so
z ∈ (0.0356, 0.0357) ⇔ (1+z)² brackets 1/0.9324. -/
theorem ss433_gamma_sq : (1.0356 : ℝ) ^ 2 < 1 / (1 - 0.26 ^ 2) ∧ 1 / (1 - (0.26 : ℝ) ^ 2) < 1.0357 ^ 2 := by
  constructor <;> norm_num

end WikiPhysics.AstrophysicalXraySource
