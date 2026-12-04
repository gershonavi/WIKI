import WikiPhysics.Basic

/-!
# בארן (יחידה) — the barn, 10⁻²⁸ m²

Conversions, the circle of equal area, the natural-units conversion `(ħc)² = 0.3894 mb·GeV²`,
geometric nuclear cross sections, and luminosity bookkeeping.
-/

namespace WikiPhysics.Barn
open WikiPhysics

/-- 1 b = 10⁻²⁸ m² = 100 fm² (1 fm = 10⁻¹⁵ m), a square of side 10 fm. -/
theorem barn_fm2 : (1e-28 : ℝ) = 100 * (1e-15) ^ 2 ∧ (1e-28 : ℝ) = (10 * 1e-15) ^ 2 := by
  constructor <;> norm_num

/-- A circle of diameter 11.28 fm has an area of about one barn. -/
theorem circle_one_barn : 0.999e-28 < Real.pi * (11.28e-15 / 2) ^ 2 ∧
    Real.pi * (11.28e-15 / 2) ^ 2 < 1.0e-28 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  constructor <;> nlinarith

/-- `(ħc)²` in mb·GeV²: `ħc = hc/(2π)`, with `hc/e = 1.23984 × 10⁻⁶ eV·m = 1.23984 GeV·fm`, so
`(ħc)² = (hc/e · 10⁶)² / (4π²)` GeV²·fm², and 1 fm² = 10 mb. Stated with π² cleared:
`(ħc)²` lies between 0.3893 and 0.3895 mb·GeV². -/
theorem hbarc_sq :
    0.3893 * Real.pi ^ 2 < 10 * (h * c / e * 1e6) ^ 2 / 4 ∧
    10 * (h * c / e * 1e6) ^ 2 / 4 < 0.3895 * Real.pi ^ 2 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have q1 : (3.1415 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith
  have q2 : Real.pi ^ 2 < (3.1416 : ℝ) ^ 2 := by nlinarith
  unfold h c e
  constructor <;> nlinarith

/-- Geometric cross section of U-238, radius `1.2 · 238^{1/3} ≈ 7.44` fm: `π r² ≈ 1.74` b. -/
theorem uranium_geometric : 1.7 < Real.pi * 7.44 ^ 2 / 100 ∧ Real.pi * 7.44 ^ 2 / 100 < 1.8 := by
  have p1 := Real.pi_gt_d2
  have p2 := Real.pi_lt_d2
  constructor <;> nlinarith

theorem cube_root_238 : (6.19 : ℝ) ^ 3 < 238 ∧ (238 : ℝ) < 6.20 ^ 3 := by
  constructor <;> norm_num

/-- 8 hours at 300 μb⁻¹ s⁻¹ is 8.64 × 10⁶ μb⁻¹ = 8.64 pb⁻¹ = 0.00864 fb⁻¹. -/
theorem eight_hours : (300 : ℝ) * 28800 = 8.64e6 ∧ (8.64e6 : ℝ) / 1e6 = 8.64 ∧ (8.64 : ℝ) / 1000 = 0.00864 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

/-- Events = cross section × integrated luminosity: Higgs production (≈ 55 pb = 55 000 fb) in
140 fb⁻¹ gives about 7.7 million Higgs bosons. -/
theorem higgs_count : (55000 : ℝ) * 140 = 7.7e6 := by norm_num

/-- Peak LHC luminosity in 2012, 6760 μb⁻¹ s⁻¹ = 6.76 × 10³³ cm⁻² s⁻¹ (1 μb = 10⁻³⁰ cm²). -/
theorem lhc_peak : (6760 : ℝ) * 1e30 = 6.76e33 := by norm_num

end WikiPhysics.Barn
