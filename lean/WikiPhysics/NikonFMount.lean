import WikiPhysics.Basic

/-!
# Nikon F-mount — calcium in fluorite elements, frame geometry, fisheyes, teleconverters

* Experimental axiom: the standard atomic weight of calcium, Ar(Ca) = 40.078 ± 0.004
  (CIAAW/IUPAC). Calcium is the metal of the fluorite (CaF₂) elements of the "FL" Nikkors.
* Within (honest note: a consistency check with the IUPAC isotopic abundances and the AME
  atomic masses, not an independent measurement): the abundance-weighted mean of the six stable
  isotopes, 40.0780.
* Excluded: pure ⁴⁰Ca (39.9626), the round value 40.0 and 40.1.
* Calculations: molar mass of CaF₂ from the bar; FX/DX diagonal ratio for the nominal
  36×24 and 24×16 frames (exactly 1.5); FTZ adapter depth 46.5 − 16 = 30.5 mm; circle of the
  6 mm equidistant fisheye (≈ 23.04 mm < 24 mm) and of the 8 mm equidistant model (> 24 mm);
  orthographic 10 mm circle; teleconverter f-number factors k²; entrance pupils of the fast
  telephotos versus their barrel diameters; thin-lens 1:1 distance 4f.
-/

namespace WikiPhysics.NikonFMount

axiom arCa : ℝ
axiom ciaaw_calcium : (pm 40.078 0.004).mem arCa

/-- Abundance-weighted mean of ⁴⁰Ca, ⁴²Ca, ⁴³Ca, ⁴⁴Ca, ⁴⁶Ca, ⁴⁸Ca (IUPAC abundances, AME masses). -/
def isotopicMean : ℝ :=
  0.96941 * 39.962590863 + 0.00647 * 41.95861783 + 0.00135 * 42.95876643 +
    0.02086 * 43.9554815 + 0.00004 * 45.953689 + 0.00187 * 47.95252276

theorem isotopic_mean_within_error_bar : (pm 40.078 0.004).mem isotopicMean := by
  unfold isotopicMean pm Bar.mem; constructor <;> norm_num

theorem abundances_sum_to_one :
    (0.96941 : ℝ) + 0.00647 + 0.00135 + 0.02086 + 0.00004 + 0.00187 = 1 := by norm_num

theorem pure_ca40_excluded : ¬ (pm 40.078 0.004).mem (39.962590863 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨h, _⟩; norm_num at h

theorem forty_excluded : ¬ (pm 40.078 0.004).mem (40.0 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨h, _⟩; norm_num at h

theorem forty_point_one_excluded : ¬ (pm 40.078 0.004).mem (40.1 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨_, h⟩; norm_num at h

/-- Molar mass of CaF₂ (g/mol) with Ar(F) = 18.998403162. -/
theorem caf2_molar_mass_bounds :
    (78.0708 : ℝ) ≤ arCa + 2 * 18.998403162 ∧ arCa + 2 * 18.998403162 ≤ 78.0789 := by
  obtain ⟨h1, h2⟩ := ciaaw_calcium
  constructor <;> linarith

/-- The squared diagonals of 36×24 and 24×16 are in ratio 2.25 = 1.5². -/
theorem dx_crop_factor :
    ((36 : ℝ) ^ 2 + 24 ^ 2) / (24 ^ 2 + 16 ^ 2) = 1.5 ^ 2 := by norm_num

/-- Real DX sensor 23.6×15.6 mm: crop factor between 1.52 and 1.53. -/
theorem dx_real_crop :
    (1.52 : ℝ) ^ 2 < ((36 : ℝ) ^ 2 + 24 ^ 2) / (23.6 ^ 2 + 15.6 ^ 2) ∧
      ((36 : ℝ) ^ 2 + 24 ^ 2) / (23.6 ^ 2 + 15.6 ^ 2) < 1.53 ^ 2 := by
  constructor <;> norm_num

theorem ftz_depth : (46.5 : ℝ) - 16 = 30.5 := by norm_num

/-- 6 mm equidistant fisheye, 220°: circle diameter 2·f·θ with θ = 110° = 11π/18. -/
theorem fisheye_6mm_circle :
    (23.03 : ℝ) < 2 * 6 * (11 * Real.pi / 18) ∧ 2 * 6 * (11 * Real.pi / 18) < (24 : ℝ) := by
  have h1 := Real.pi_gt_d4; have h2 := Real.pi_lt_d4
  constructor <;> nlinarith

/-- The 8 mm, 180° lens as an equidistant fisheye would need a circle 8π > 24 mm. -/
theorem fisheye_8mm_equidistant_too_big : (24 : ℝ) < 2 * 8 * (Real.pi / 2) := by
  have h1 := Real.pi_gt_d2
  nlinarith

/-- Orthographic 10 mm: r = f sin 90° = 10 mm, circle 20 mm. -/
theorem op_10mm_circle : (2 : ℝ) * 10 * 1 = 20 := by norm_num

/-- Teleconverters: the f-number grows by k, the exposure factor by k². -/
theorem teleconverter_factors :
    (1.4 : ℝ) ^ 2 = 1.96 ∧ (1.7 : ℝ) ^ 2 = 2.89 ∧ (2 : ℝ) ^ 2 = 4 ∧ (1.25 : ℝ) ^ 2 = 1.5625 ∧
      (2.8 : ℝ) * 1.4 = 3.92 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Entrance pupils D = f/N of the fast telephotos are smaller than the barrels. -/
theorem pupils_fit :
    (300 : ℝ) / 2 = 150 ∧ (150 : ℝ) < 183 ∧ (600 : ℝ) / 4 = 150 ∧ (150 : ℝ) < 177 ∧
      (800 : ℝ) / 5.6 < 163 ∧ (2000 : ℝ) / 11 < 262 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Full-stop sequence: (√2)⁸ = 16, so f/1.4 → f/22 is about eight stops (1.4·16 = 22.4). -/
theorem stop_sequence : (Real.sqrt 2) ^ 8 = 16 ∧ (1.4 : ℝ) * 16 = 22.4 := by
  constructor
  · have h : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    calc (Real.sqrt 2) ^ 8 = ((Real.sqrt 2) ^ 2) ^ 4 := by ring
      _ = 16 := by rw [h]; norm_num
  · norm_num

/-- Thin lens at 1:1: object-to-image distance 4f; for f = 60 mm that is 240 mm > 219 mm. -/
theorem macro_one_to_one : (4 : ℝ) * 60 = 240 ∧ (219 : ℝ) < 240 ∧ (4 : ℝ) * 105 = 420 ∧ (310 : ℝ) < 420 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

end WikiPhysics.NikonFMount
