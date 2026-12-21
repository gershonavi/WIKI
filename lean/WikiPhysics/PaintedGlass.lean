import WikiPhysics.Basic

/-!
# Painted glass — enamel expansion mismatch, coloured glass, gold leaf

* Experimental axiom: the standard atomic weight of gold, Ar(Au) = 196.966570 ± 0.000004
  (CIAAW/IUPAC); gold leaf is used in glass gilding and reverse painting.
* Within (honest note: gold is mononuclidic, so this is an identity check between the CIAAW
  value and the AME atomic mass of ¹⁹⁷Au, not an independent measurement): 196.96656879.
* Excluded: the round value 197, 196.97 and Ar(Pt) = 195.084.
* Calculations: enamel mismatch stress E·Δα·ΔT/(1 − ν) for Δα = 1 × 10⁻⁶ /K and ΔT = 500 K
  (≈ 44.9 MPa); area of gold leaf from one gram at 0.1 µm (≈ 0.518 m²); Beer–Lambert
  doubling of the path squares the internal transmission; apparent depth t/n of reverse
  painting behind 4 mm of glass (≈ 2.67 mm).
-/

namespace WikiPhysics.PaintedGlass

axiom arAu : ℝ
axiom ciaaw_gold : (pm 196.966570 0.000004).mem arAu

theorem au197_mass_within_error_bar : (pm 196.966570 0.000004).mem (196.96656879 : ℝ) := by
  unfold pm Bar.mem; constructor <;> norm_num

theorem round_197_excluded : ¬ (pm 196.966570 0.000004).mem (197 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨_, h⟩; norm_num at h

theorem rounded_196_97_excluded : ¬ (pm 196.966570 0.000004).mem (196.97 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨_, h⟩; norm_num at h

theorem platinum_excluded : ¬ (pm 196.966570 0.000004).mem (195.084 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨h, _⟩; norm_num at h

/-- Enamel stress for E = 70 GPa, Δα = 10⁻⁶ /K, ΔT = 500 K, ν = 0.22: between 44.8 and 44.9 MPa. -/
theorem enamel_stress :
    (44.8 : ℝ) < 70e3 * 1e-6 * 500 / (1 - 0.22) ∧ (70e3 : ℝ) * 1e-6 * 500 / (1 - 0.22) < 44.9 := by
  constructor <;> norm_num

/-- One gram of gold (ρ = 19.32 g/cm³) beaten to 0.1 µm covers about 0.518 m². -/
theorem gold_leaf_area :
    (0.517 : ℝ) < 1 / (19.32e6 * 1e-7) ∧ (1 : ℝ) / (19.32e6 * 1e-7) < 0.518 := by
  constructor <;> norm_num

/-- Beer–Lambert: T(2d) = T(d)² for any internal transmission per unit thickness. -/
theorem beer_lambert_double (a d : ℝ) : Real.exp (-(a * (2 * d))) = Real.exp (-(a * d)) ^ 2 := by
  rw [sq, ← Real.exp_add]; congr 1; ring

/-- Reverse painting seen through 4 mm of glass with n = 1.5 appears 8/3 mm deep. -/
theorem apparent_depth : (4 : ℝ) / 1.5 = 8 / 3 := by norm_num

end WikiPhysics.PaintedGlass
