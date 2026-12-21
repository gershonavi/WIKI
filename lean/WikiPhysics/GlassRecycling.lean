import WikiPhysics.Basic

/-!
# Glass recycling — energy, process CO₂ and the carbon in it

* Experimental axiom: the standard atomic weight of carbon, given by IUPAC/CIAAW as the
  interval [12.0096, 12.0116] (natural variation of ¹³C/¹²C). It enters every CO₂ mass in the
  article (M(CO₂) = Ar(C) + 2 Ar(O)).
* Within: the isotopic mean for a representative composition, 12 × 0.9893 + 13.0033548 ×
  0.0107 = 12.0107 (¹²C has mass exactly 12 by definition).
* Excluded: pure ¹²C (12), pure ¹³C (13.0034), and carbon with 1.5 % ¹³C (12.015); the
  interval corresponds to ¹³C abundances between 0.957 % and 1.156 %.
* Calculations: the theoretical energy saving of melting 100 % cullet (29.4 %) and per 10 %
  cullet (2.94 %); CO₂ released by decomposing the carbonates for one tonne of soda-lime glass
  (13 % Na₂O, 10 % CaO, 3 % MgO → 203.6 kg); the CO₂ from the extra fuel; the truck distance
  that would cancel the 315 kg saving; the number of bottles in a deposit-machine hopper.
-/

namespace WikiPhysics.GlassRecycling

def carbonBar : Bar := ⟨12.0096, 12.0116⟩

axiom arC : ℝ
axiom ciaaw_carbon : carbonBar.mem arC

theorem isotopic_mean_within_error_bar :
    carbonBar.mem ((12 : ℝ) * 0.9893 + 13.0033548 * 0.0107) := by
  unfold carbonBar Bar.mem; constructor <;> norm_num

theorem pure_c12_excluded : ¬ carbonBar.mem (12 : ℝ) := by
  unfold carbonBar Bar.mem; rintro ⟨h, _⟩; norm_num at h

theorem pure_c13_excluded : ¬ carbonBar.mem (13.0033548 : ℝ) := by
  unfold carbonBar Bar.mem; rintro ⟨_, h⟩; norm_num at h

theorem enriched_c13_excluded : ¬ carbonBar.mem ((12 : ℝ) * 0.985 + 13.0033548 * 0.015) := by
  unfold carbonBar Bar.mem; rintro ⟨_, h⟩; norm_num at h

/-- ¹³C abundance range that the interval allows: (Ar − 12)/1.0033548. -/
theorem c13_range :
    (0.00956 : ℝ) < (12.0096 - 12) / 1.0033548 ∧ (12.0116 - 12 : ℝ) / 1.0033548 < 0.01157 := by
  constructor <;> norm_num

theorem energy_saving :
    (0.293 : ℝ) < (2.671 - 1.886) / 2.671 ∧ (2.671 - 1.886 : ℝ) / 2.671 < 0.294 ∧
      (0.0293 : ℝ) < 0.1 * (2.671 - 1.886) / 2.671 ∧ (0.1 : ℝ) * (2.671 - 1.886) / 2.671 < 0.0294 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- kg CO₂ per tonne of glass: Na₂O 130 kg, CaO 100 kg, MgO 30 kg (M(CO₂) = 44.009). -/
theorem carbonate_co2 :
    (203.5 : ℝ) < 130 * 44.009 / 61.979 + 100 * 44.009 / 56.077 + 30 * 44.009 / 40.304 ∧
      (130 : ℝ) * 44.009 / 61.979 + 100 * 44.009 / 56.077 + 30 * 44.009 / 40.304 < 203.6 := by
  constructor <;> norm_num

theorem co2_molar_mass : (12.011 : ℝ) + 2 * 15.999 = 44.009 := by norm_num

/-- Extra fuel: 0.785 GJ/t of natural gas at 56.1 kg CO₂/GJ. -/
theorem fuel_co2 : (44 : ℝ) < 0.785 * 56.1 ∧ (0.785 : ℝ) * 56.1 < 44.1 := by
  constructor <;> norm_num

/-- Truck at 0.062 kg CO₂ per tonne-km: distance that uses up 315 kg per tonne. -/
theorem breakeven_distance : (5080 : ℝ) < 315 / 0.062 ∧ (315 : ℝ) / 0.062 < 5081 := by
  constructor <;> norm_num

/-- Hopper 1.5 × 1.5 × 0.5 m³ of cullet at 1400 kg/m³, 0.2 kg bottles. -/
theorem hopper_bottles : (1.5 : ℝ) * 1.5 * 0.5 * 1400 / 0.2 = 7875 := by norm_num

end WikiPhysics.GlassRecycling
