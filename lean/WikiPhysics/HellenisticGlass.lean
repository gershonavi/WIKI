import WikiPhysics.Basic

/-!
# Hellenistic glass — natron batch, antimony and gold leaf

* Experimental axiom: the standard atomic weight of antimony, Ar(Sb) = 121.760 ± 0.001
  (IUPAC/CIAAW). Antimony compounds were the opacifiers (calcium and lead antimonates) of the
  coloured core-formed and mosaic glass, and antimony was used to decolourise the transparent
  tableware of the 2nd–1st century BC.
* Within: the isotopic mean of ¹²¹Sb (57.21 %, 120.9038157) and ¹²³Sb (42.79 %, 122.9042140),
  121.7598. Honest note: a consistency check between two IUPAC tables; the margin is small
  (0.0008).
* Excluded: tin (118.71), the plain mean of the mass numbers (122), pure ¹²¹Sb.
* Calculations: Na₂O yield of trona (natron) and the mass needed for 160 kg Na₂O; CaCO₃ needed
  for 80 kg CaO; the fraction of the batch lost as gas; mass of gold in a gold-sandwich bowl;
  cane drawing (volume conservation); glass in the 10 000 Rhodian beads.
-/

namespace WikiPhysics.HellenisticGlass

axiom arSb : ℝ
axiom ciaaw_antimony : (pm 121.760 0.001).mem arSb

theorem isotopic_mean_within_error_bar :
    (pm 121.760 0.001).mem ((120.9038157 : ℝ) * 0.5721 + 122.9042140 * 0.4279) := by
  unfold pm Bar.mem; constructor <;> norm_num

theorem tin_excluded : ¬ (pm 121.760 0.001).mem (118.71 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨h, _⟩; norm_num at h

theorem mass_number_mean_excluded : ¬ (pm 121.760 0.001).mem (((121 : ℝ) + 123) / 2) := by
  unfold pm Bar.mem; rintro ⟨_, h⟩; norm_num at h

theorem sb121_excluded : ¬ (pm 121.760 0.001).mem (120.9038157 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨h, _⟩; norm_num at h

/-- Trona Na₃(CO₃)(HCO₃)·2H₂O, M = 226.02 g/mol, gives 1.5 mol Na₂O (61.979 g/mol). -/
theorem trona_yield :
    (0.4113 : ℝ) < 1.5 * 61.979 / 226.023 ∧ (1.5 : ℝ) * 61.979 / 226.023 < 0.4114 := by
  constructor <;> norm_num

theorem trona_needed :
    (388.9 : ℝ) < 160 / (1.5 * 61.979 / 226.023) ∧ (160 : ℝ) / (1.5 * 61.979 / 226.023) < 389.1 := by
  constructor <;> norm_num

theorem calcite_needed :
    (142.7 : ℝ) < 80 * 100.087 / 56.077 ∧ (80 : ℝ) * 100.087 / 56.077 < 142.9 := by
  constructor <;> norm_num

/-- Gas lost: (389 − 160) + (142.8 − 80) of a 1291.8 kg batch. -/
theorem batch_loss :
    (0.225 : ℝ) < ((389 - 160) + (142.8 - 80)) / (700 + 60 + 142.8 + 389) ∧
      ((389 : ℝ) - 160 + (142.8 - 80)) / (700 + 60 + 142.8 + 389) < 0.226 := by
  constructor <;> norm_num

/-- Gold leaf 0.1 μm thick, 19 300 kg/m³, over 0.03 m²: grams of gold. -/
theorem gold_sandwich : (19300 : ℝ) * 0.1e-6 * 0.03 * 1000 = 0.0579 := by norm_num

/-- Drawing a 20 mm cane to 2 mm: length grows by the area ratio. -/
theorem cane_drawing : ((20 : ℝ) / 2) ^ 2 = 100 := by norm_num

theorem rhodes_beads : (10000 : ℝ) * 1 / 1000 = 10 := by norm_num

end WikiPhysics.HellenisticGlass
