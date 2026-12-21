import WikiPhysics.Basic

/-!
# Steuben Glass Works — iridescent films, lead crystal and total internal reflection

* Experimental axiom: the standard atomic weight of lead (the lead of lead crystal), which
  CIAAW/IUPAC gives as the interval [206.14, 207.94]. Honest note: the very wide interval
  reflects natural variation of radiogenic ²⁰⁶Pb, ²⁰⁷Pb and ²⁰⁸Pb between ore deposits, not a
  measurement uncertainty (this variation is what lets lead isotopes trace the origin of glass).
* Within (a consistency check of a representative composition and AME masses, not an
  independent measurement): 0.014·m(²⁰⁴Pb) + 0.241·m(²⁰⁶Pb) + 0.221·m(²⁰⁷Pb) + 0.524·m(²⁰⁸Pb).
* Excluded: pure ²⁰⁸Pb, pure ²⁰⁶Pb and the round value 208.
* Calculations: quarter-wave peak λ = 4nd of an oxide film (n = 2.0, d = 75 nm gives 600 nm);
  Fresnel reflectance of soda-lime glass and lead crystal; sine of the critical angle 1/n;
  Carder's design rate (8000 designs in 29 years).
-/

namespace WikiPhysics.SteubenGlass

def pbBar : Bar := ⟨206.14, 207.94⟩

axiom arPb : ℝ
axiom ciaaw_lead : pbBar.mem arPb

def representativeMean : ℝ :=
  0.014 * 203.973044 + 0.241 * 205.974465 + 0.221 * 206.975897 + 0.524 * 207.976653

theorem representative_mean_within_error_bar : pbBar.mem representativeMean := by
  unfold representativeMean pbBar Bar.mem; constructor <;> norm_num

theorem abundances_sum_to_one : (0.014 : ℝ) + 0.241 + 0.221 + 0.524 = 1 := by norm_num

theorem pure_pb208_excluded : ¬ pbBar.mem (207.976653 : ℝ) := by
  unfold pbBar Bar.mem; rintro ⟨_, h⟩; norm_num at h

theorem pure_pb206_excluded : ¬ pbBar.mem (205.974465 : ℝ) := by
  unfold pbBar Bar.mem; rintro ⟨h, _⟩; norm_num at h

theorem round_208_excluded : ¬ pbBar.mem (208 : ℝ) := by
  unfold pbBar Bar.mem; rintro ⟨_, h⟩; norm_num at h

/-- Quarter-wave reflection peak λ = 4 n d for n = 2.0 and d = 75 nm: 600 nm (orange-gold). -/
theorem quarter_wave_peak : (4 : ℝ) * 2.0 * 75 = 600 := by norm_num

/-- Thickness for a peak at 580 nm: 580/(4·2.0) = 72.5 nm. -/
theorem gold_thickness : (580 : ℝ) / (4 * 2.0) = 72.5 := by norm_num

/-- One surface of soda-lime glass (n = 1.52) reflects 4.25–4.26 %. -/
theorem fresnel_soda_lime :
    (0.0425 : ℝ) < ((1.52 - 1) / (1.52 + 1)) ^ 2 ∧ ((1.52 - 1) / (1.52 + 1) : ℝ) ^ 2 < 0.0426 := by
  constructor <;> norm_num

/-- Lead crystal (n = 1.56): ((0.56)/(2.56))² = 0.21875² = 0.0478515625. -/
theorem fresnel_lead_crystal : ((1.56 - 1) / (1.56 + 1) : ℝ) ^ 2 = 0.0478515625 := by norm_num

/-- Sine of the critical angle 1/n: 0.657–0.658 for soda-lime, 0.641–0.642 for lead crystal. -/
theorem critical_sine_soda_lime : (0.657 : ℝ) < 1 / 1.52 ∧ (1 / 1.52 : ℝ) < 0.658 := by
  constructor <;> norm_num

theorem critical_sine_lead_crystal : (0.641 : ℝ) < 1 / 1.56 ∧ (1 / 1.56 : ℝ) < 0.642 := by
  constructor <;> norm_num

/-- Carder (1903–1932): more than 8000 designs in 29 years, 275–276 a year. -/
theorem carder_rate : (275 : ℝ) < 8000 / (1932 - 1903) ∧ (8000 : ℝ) / (1932 - 1903) < 276 := by
  constructor <;> norm_num

end WikiPhysics.SteubenGlass
