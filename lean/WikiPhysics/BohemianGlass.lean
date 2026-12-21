import WikiPhysics.Basic

/-!
# Bohemian glass — a potash-lime glass without lead, and the EU crystal categories

* Experimental axiom: PbO in the Corning archaeological reference glass D (a potash-lime
  glass modelled on central-European glass of the 17th–19th centuries), re-measured by
  LA-ICP-MS at 193 nm: 0.241 ± 0.003 wt% (Wagner et al. 2012, mean ± standard deviation of
  seven measurements; a precision bar, not a full uncertainty budget).
* Within (consistency of two independent determinations): the bar overlaps the other
  literature value 0.23 ± 0.01 wt% — both contain 0.239.
* Excluded: Brill's recommended 0.48 wt% (the reason for the re-evaluation), the 1 % that the
  article says suffices for "crystal" in the USA, and the 24 % / 30 % PbO thresholds of the EU
  lead-crystal categories (Directive 69/493/EEC). The glass is lead-free in every sense the
  article uses.
* Calculations: PbO → Pb conversion (0.223–0.224 wt% Pb); the K₂O content 11.3 wt% passes the
  ≥ 10 % composition criterion of the EU "crystallin" category; normal-incidence reflectance
  ((n−1)/(n+1))² for n = 1.52 (4.25–4.26 %) and n = 1.545 (4.58–4.59 %); the bead mass ratio
  (18/3)³ = 216; mass of a 51.7 cm³ glass at the lead-crystal density 2.90.
-/

namespace WikiPhysics.BohemianGlass

axiom pbo : ℝ
axiom wagner2012 : (pm 0.241 0.003).mem pbo

theorem independent_determination_within_error_bar :
    ∃ x : ℝ, (pm 0.241 0.003).mem x ∧ (pm 0.23 0.01).mem x :=
  ⟨0.239, by constructor <;> constructor <;> norm_num⟩

theorem brill_recommended_excluded : ¬ (pm 0.241 0.003).mem (0.48 : ℝ) := by
  rintro ⟨_, h⟩; norm_num at h

theorem us_one_percent_excluded : ¬ (pm 0.241 0.003).mem (1 : ℝ) := by
  rintro ⟨_, h⟩; norm_num at h

theorem lead_crystal_excluded : ¬ (pm 0.241 0.003).mem (24 : ℝ) := by
  rintro ⟨_, h⟩; norm_num at h

theorem full_lead_crystal_excluded : ¬ (pm 0.241 0.003).mem (30 : ℝ) := by
  rintro ⟨_, h⟩; norm_num at h

/-- From the axiom: the glass has less than 1 % PbO. -/
theorem below_one_percent : pbo < 1 := by
  have h := wagner2012.2; norm_num at h; linarith

/-- Pb mass fraction from PbO: × 207.2 / (207.2 + 15.999). -/
theorem lead_metal_window :
    (0.223 : ℝ) < 0.241 * 207.2 / (207.2 + 15.999) ∧ (0.241 : ℝ) * 207.2 / (207.2 + 15.999) < 0.224 := by
  constructor <;> norm_num

theorem potash_passes_crystallin_criterion : (10 : ℝ) ≤ 11.3 := by norm_num

/-- Fresnel reflectance at normal incidence. -/
noncomputable def refl (n : ℝ) : ℝ := ((n - 1) / (n + 1)) ^ 2

theorem refl_soda_lime : 0.0425 < refl 1.52 ∧ refl 1.52 < 0.0426 := by
  unfold refl; constructor <;> norm_num

theorem refl_lead_crystal : 0.0458 < refl 1.545 ∧ refl 1.545 < 0.0459 := by
  unfold refl; constructor <;> norm_num

theorem lead_crystal_reflects_more : refl 1.52 < refl 1.545 := by
  unfold refl; norm_num

theorem bead_mass_ratio : ((18 : ℝ) / 3) ^ 3 = 216 := by norm_num

theorem lead_crystal_glass_mass : (149 : ℝ) < 2.90 * 51.7 ∧ (2.90 : ℝ) * 51.7 < 150 := by
  constructor <;> norm_num

end WikiPhysics.BohemianGlass
