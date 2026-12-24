import WikiPhysics.Basic

/-!
# Apsidal precession — Mercury's anomalous perihelion advance against general relativity

* Experimental axiom: the part of Mercury's perihelion advance not explained by planetary
  perturbations and solar oblateness, 42.98 ± 0.04 arcsec per century (value quoted in Will's
  Living Review, from modern ephemerides).
* within_error_bar: general relativity, Δφ = 6πGM/(c² a (1 − e²)) per orbit with
  GM_⊙ = 1.32712440018 × 10²⁰ m³/s², a = 5.7909 × 10¹⁰ m, e = 0.20563, times 36525/87.969 orbits per
  century, gives 42.98″ (computed with π ∈ (3.1415, 3.1416)), inside the bar.
  Exclusions: the special-relativistic estimate (one sixth, ≈ 7.16″) and Newtonian gravity (0″).
* Arithmetic: Earth's apsidal (112 000 yr) and axial (26 000 yr) precessions combine to a
  climatic-precession period 1/(1/26000 + 1/112000) ≈ 21 100 yr.
-/

namespace WikiPhysics.ApsidalPrecession

def mercuryAnomaly : Bar := ⟨42.98 - 0.04, 42.98 + 0.04⟩

axiom dPhiMercury : ℝ
axiom dPhiMercury_measured : mercuryAnomaly.mem dPhiMercury

/-- The GR value without π, per unit π: 6 GM/(c² a (1−e²)) × orbits × arcsec/rad. -/
noncomputable def grPerPi : ℝ :=
  6 * 1.32712440018e20 / (299792458^2 * 5.7909e10 * (1 - 0.20563^2)) * (36525 / 87.969) * 206264.806

theorem grPerPi_bounds : (13.681 : ℝ) ≤ grPerPi ∧ grPerPi ≤ (13.682 : ℝ) := by
  unfold grPerPi; constructor <;> norm_num

theorem within_error_bar : mercuryAnomaly.mem (Real.pi * grPerPi) := by
  obtain ⟨g1, g2⟩ := grPerPi_bounds
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  constructor
  · show (42.98 - 0.04 : ℝ) ≤ Real.pi * grPerPi; nlinarith
  · show Real.pi * grPerPi ≤ (42.98 + 0.04 : ℝ); nlinarith

theorem special_relativity_excluded : ¬ mercuryAnomaly.mem (Real.pi * grPerPi / 6) := by
  obtain ⟨_, g2⟩ := grPerPi_bounds
  have p2 := Real.pi_lt_d4
  rintro ⟨h, _⟩
  have h' : (42.98 - 0.04 : ℝ) ≤ Real.pi * grPerPi / 6 := h
  nlinarith [Real.pi_pos]

theorem newtonian_excluded : ¬ mercuryAnomaly.mem 0 := by
  rintro ⟨h, _⟩
  have h' : (42.98 - 0.04 : ℝ) ≤ 0 := h
  norm_num at h'

theorem climatic_precession :
    (21100 : ℝ) ≤ 1 / (1 / 26000 + 1 / 112000) ∧ 1 / (1 / 26000 + 1 / 112000) ≤ (21102 : ℝ) := by
  constructor <;> norm_num

end WikiPhysics.ApsidalPrecession
