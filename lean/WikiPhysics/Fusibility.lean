import WikiPhysics.Basic

/-!
# Fusibility — the tin–lead eutectic and the failure of the ideal-solution model

* Experimental axiom: the Pb–Sn eutectic temperature, 183 °C as given in standard references
  (Askeland; Callister), taken with ± 1 °C for the rounding to whole degrees — a weak,
  rounding-type bar, stated honestly.
* Within: the NIST CALPHAD assessment (Karakaya & Thompson; Ohtani et al.), 182.2 °C — a
  thermodynamic model fitted to the measured phase diagram, so this is consistency, but of a
  model with many data, not of a single fit.
* Excluded: the melting points of pure tin (231.928 °C) and lead (327.462 °C), and the
  ideal-solution (Schröder–van Laar) "eutectic" of 80 °C. That the ideal model fails is also
  proved directly: at 183 °C (456.15 K) the ideal liquidus mole fractions
  exp(ΔH/R·(1/T_m − 1/T)) of Sn and Pb already add up to more than 1.5, so an ideal liquid
  would still be stable far below 183 °C. (ΔH_fus: Sn 7030, Pb 4774 J/mol; T_m 505.078 and
  600.61 K.)
* Calculations: the eutectic composition 61.9 wt% Sn is 73.9 mol% Sn.
-/

namespace WikiPhysics.Fusibility

axiom tEut : ℝ
axiom handbook_eutectic : (pm 183 1).mem tEut

theorem calphad_within_error_bar : (pm 183 1).mem (182.2 : ℝ) := by
  constructor <;> norm_num

theorem tin_melting_excluded : ¬ (pm 183 1).mem (231.928 : ℝ) := by
  rintro ⟨_, h⟩; norm_num at h

theorem lead_melting_excluded : ¬ (pm 183 1).mem (327.462 : ℝ) := by
  rintro ⟨_, h⟩; norm_num at h

theorem ideal_eutectic_excluded : ¬ (pm 183 1).mem (80.3 : ℝ) := by
  rintro ⟨h, _⟩; norm_num at h

/-- R in J/(mol·K). -/
def Rg : ℝ := 8.314462618

noncomputable def argSn : ℝ := 7030 / Rg * (1 / 505.078 - 1 / 456.15)
noncomputable def argPb : ℝ := 4774 / Rg * (1 / 600.61 - 1 / 456.15)

/-- At 183 °C the ideal liquidus fractions of Sn and Pb sum to more than 1.5 (via 1 + x ≤ eˣ). -/
theorem ideal_liquidus_sum_exceeds_one :
    (1.5 : ℝ) < Real.exp argSn + Real.exp argPb := by
  have h1 := Real.add_one_le_exp argSn
  have h2 := Real.add_one_le_exp argPb
  have hs : argSn + 1 + (argPb + 1) > 1.5 := by
    unfold argSn argPb Rg; norm_num
  linarith

theorem eutectic_mole_fraction :
    (0.739 : ℝ) < (61.9 / 118.71) / (61.9 / 118.71 + 38.1 / 207.2) ∧
      (61.9 / 118.71) / (61.9 / 118.71 + 38.1 / 207.2) < (0.740 : ℝ) := by
  constructor <;> norm_num

end WikiPhysics.Fusibility
