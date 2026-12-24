import WikiPhysics.Basic

/-!
# Area density — column density of Earth's atmosphere, paper and fabric conversions

* Experimental axiom: mass of Earth's dry atmosphere 5.1352 ± 0.0003 × 10¹⁸ kg
  (Trenberth & Smith 2005, J. Climate 18, 864).
* Propagated with Earth's surface area 5.10066 × 10¹⁴ m² (taken as exact here): the dry-air
  column density lies in [10067, 10069] kg/m². This is propagation of the bar only.
* Exclusion: the naive column p₀/g = 101325/9.80665 ≈ 10332 kg/m² (sea-level standard pressure)
  is excluded — even after adding ~25 kg/m² of water vapour, the mean column is ~2.4 % smaller,
  because much of the surface lies above sea level. (Weak in the sense that the exclusion is
  far outside the bar; it tests only that "standard pressure" is not the global mean.)
* Algebra/arithmetic: ρ_A = ρ·l; 1 oz/yd² = 33.906 g/m²; an 80 g/m² A4 sheet weighs 5 g.
-/

namespace WikiPhysics.AreaDensity

def dryAtmMass : Bar := ⟨5.1352e18 - 0.0003e18, 5.1352e18 + 0.0003e18⟩

axiom mDry : ℝ
axiom mDry_measured : dryAtmMass.mem mDry

noncomputable def column (m : ℝ) : ℝ := m / 5.10066e14

theorem column_within (m : ℝ) (hm : dryAtmMass.mem m) :
    (10067 : ℝ) ≤ column m ∧ column m ≤ (10069 : ℝ) := by
  obtain ⟨h1, h2⟩ := hm
  have h1' : (5.1352e18 - 0.0003e18 : ℝ) ≤ m := h1
  have h2' : m ≤ (5.1352e18 + 0.0003e18 : ℝ) := h2
  unfold column
  constructor
  · rw [le_div_iff₀ (by norm_num)]; linarith
  · rw [div_le_iff₀ (by norm_num)]; linarith

/-- The sea-level value p₀/g, even with 25 kg/m² of vapour removed, is not the dry column. -/
theorem naive_column_excluded (m : ℝ) (hm : dryAtmMass.mem m) :
    column m ≠ 101325 / 9.80665 - 25 := by
  intro h
  have := (column_within m hm).2
  rw [h] at this
  rw [sub_le_iff_le_add, div_le_iff₀ (by norm_num)] at this
  norm_num at this

theorem slab (ρ l A : ℝ) (hA : A ≠ 0) : (ρ * (l * A)) / A = ρ * l := by
  rw [mul_div_assoc, mul_div_assoc, div_self hA, mul_one]

/-- 1 oz = 28.349523125 g and 1 yd² = 0.83612736 m² (exact definitions). -/
theorem oz_per_yd2 :
    (33.905 : ℝ) ≤ 28.349523125 / 0.83612736 ∧ 28.349523125 / 0.83612736 ≤ (33.906 : ℝ) := by
  constructor <;> norm_num

/-- A4 = 0.210 m × 0.297 m; at 80 g/m² a sheet weighs 4.99 g and a ream of 500 weighs 2.495 kg. -/
theorem a4_sheet : (80 : ℝ) * (0.210 * 0.297) = 4.9896 ∧ (500 : ℝ) * 4.9896 = 2494.8 := by
  constructor <;> norm_num

end WikiPhysics.AreaDensity
