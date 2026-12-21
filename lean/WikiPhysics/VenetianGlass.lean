import WikiPhysics.Basic

/-!
# Venetian glass — manganese decolouring, murrine canes, the working year and dated beads

* Experimental axiom: the standard atomic weight of manganese (the decolouring agent of
  cristallo), Ar(Mn) = 54.938043 ± 0.000002 (CIAAW/IUPAC).
* Within (honest note: an identity check — manganese has a single stable isotope, so this only
  compares the CIAAW value with the AME atomic mass of ⁵⁵Mn, not an independent measurement).
* Excluded: the round value 55 and the value 54.94.
* Calculations: Beer–Lambert transmission 10^(−A) when thickness is halved; murrine canes
  (cross-section area conserved: a 50 mm gather stretched 100× is 5 mm); weeks of work per
  year in the 1300s (5 months off) and 1400s (3.5 months off); the decline of Murano
  glassmakers 6000 → 1000; radiocarbon fraction exp(−t/8033) for AD 1440–1480.
-/

namespace WikiPhysics.VenetianGlass

axiom arMn : ℝ
axiom ciaaw_manganese : (pm 54.938043 0.000002).mem arMn

def massMn55 : ℝ := 54.9380439

theorem identity_within_error_bar : (pm 54.938043 0.000002).mem massMn55 := by
  unfold massMn55 pm Bar.mem; constructor <;> norm_num

theorem round_55_excluded : ¬ (pm 54.938043 0.000002).mem (55 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨_, h⟩; norm_num at h

theorem value_54_94_excluded : ¬ (pm 54.938043 0.000002).mem (54.94 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨_, h⟩; norm_num at h

/-- Murrine: a cane stretched to r times its length keeps its volume, so d² · r is constant;
from a 50 mm gather, ×100 gives 5 mm and ×2500 gives 1 mm. -/
theorem cane_100 : (5 : ℝ) ^ 2 * 100 = 50 ^ 2 := by norm_num
theorem cane_2500 : (1 : ℝ) ^ 2 * 2500 = 50 ^ 2 := by norm_num

/-- Weeks of work: 52 − 5·52/12 ≈ 30.3 in the 1300s, 52 − 3.5·52/12 ≈ 36.8 in the 1400s. -/
theorem weeks_1300s : (52 : ℝ) - 5 * 52 / 12 = 91 / 3 := by norm_num
theorem weeks_1400s : (52 : ℝ) - 3.5 * 52 / 12 = 221 / 6 := by norm_num

/-- 6000 glassmakers (1990) to 1000 (2012): a factor 6, i.e. between 7.5 % and 8 % fewer
each year (0.92²² < 1/6 < 0.925²²). -/
theorem decline_rate : (0.92 : ℝ) ^ 22 < 1 / 6 ∧ (1 / 6 : ℝ) < 0.925 ^ 22 := by
  constructor <;> norm_num

/-- Beer–Lambert: halving the thickness halves the absorbance; with A = 0.15 per 3 mm,
the 1.5 mm wall has A = 0.075. -/
theorem half_thickness : (0.15 : ℝ) * (1.5 / 3) = 0.075 := by norm_num

/-- Radiocarbon: a sample from AD 1440–1480 is 470–510 years old (before 1950). With the Libby
mean life 8033 years, the remaining fraction exp(−t/8033) is above 0.936 at 510 years
(from e^x ≥ 1 + x)… -/
theorem radiocarbon_lower : (0.936 : ℝ) < Real.exp (-((510 : ℝ) / 8033)) := by
  have h := Real.add_one_le_exp (-((510 : ℝ) / 8033))
  linarith

/-- …and below 0.945 at 470 years (from e^(−x)·e^x = 1 and e^x ≥ 1 + x). -/
theorem radiocarbon_upper : Real.exp (-((470 : ℝ) / 8033)) < 0.945 := by
  have h1 := Real.add_one_le_exp ((470 : ℝ) / 8033)
  have h3 := Real.exp_pos (-((470 : ℝ) / 8033))
  have h2 : Real.exp (-((470 : ℝ) / 8033)) * Real.exp ((470 : ℝ) / 8033) = 1 := by
    rw [← Real.exp_add]; simp
  have h4 := mul_le_mul_of_nonneg_left h1 h3.le
  nlinarith

end WikiPhysics.VenetianGlass
