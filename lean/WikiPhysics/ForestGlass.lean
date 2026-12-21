import WikiPhysics.Basic

/-!
# Forest glass — barium from wood ash, a wood budget, and a hotter furnace

* Experimental axiom: BaO in the Corning archaeological reference glass D (a potash-lime
  "forest-type" glass), 0.291 ± 0.005 wt% (Wagner et al. 2012, LA-ICP-MS at 193 nm, mean ±
  standard deviation of seven measurements — a precision bar). Barium and strontium enter
  forest glass with the wood ash, so they are used as provenance markers.
* Within (agreement of two determinations): the bar overlaps the literature value
  0.38 ± 0.09 wt% (both contain 0.29).
* Excluded: Brill's recommended 0.51 wt% and his tentative 0.33 wt%.
* Calculations: the K/(K+Na) molar fraction of the 13th-century European glass of the table
  (0.78–0.79) against the Roman one (0.02); the wood-to-glass budget of Theophilus' recipe
  (63 kg beech → 0.63 kg ash → at most 1.575 kg glass if half the ash survives as oxide); the
  extra radiative loss of a furnace at 1350 °C instead of 1150 °C, (1623/1423)⁴ ≈ 1.69; a
  large glasshouse's year of wood (67 t × 40 weeks = 2680 t) and its glass output at
  150–200 kg wood per kg (335–447 kg a week).
-/

namespace WikiPhysics.ForestGlass

axiom bao : ℝ
axiom wagner2012 : (pm 0.291 0.005).mem bao

theorem literature_value_overlaps_error_bar :
    ∃ x : ℝ, (pm 0.291 0.005).mem x ∧ (pm 0.38 0.09).mem x :=
  ⟨0.29, by constructor <;> constructor <;> norm_num⟩

theorem brill_recommended_excluded : ¬ (pm 0.291 0.005).mem (0.51 : ℝ) := by
  rintro ⟨_, h⟩; norm_num at h

theorem brill_tentative_excluded : ¬ (pm 0.291 0.005).mem (0.33 : ℝ) := by
  rintro ⟨_, h⟩; norm_num at h

/-- Molar K/(K+Na) for 17 wt% K₂O, 3 wt% Na₂O. -/
theorem medieval_potash_fraction :
    (0.78 : ℝ) < (17 / 94.196) / (17 / 94.196 + 3 / 61.979) ∧ (17 / 94.196) / (17 / 94.196 + 3 / 61.979) < (0.79 : ℝ) := by
  constructor <;> norm_num

theorem roman_potash_fraction :
    (0.5 / 94.196) / (0.5 / 94.196 + 16 / 61.979) < (0.03 : ℝ) := by norm_num

/-- 63 kg wood at 1 % ash; sand = 2 × ash; half the ash mass survives: glass = 2a + a/2. -/
theorem wood_budget : (63 : ℝ) * 0.01 * 2 + 63 * 0.01 / 2 = 1.575 := by norm_num

theorem lossless_bound_33kg : (100 : ℝ) / 3 < 34 := by norm_num

theorem radiative_ratio : (1.69 : ℝ) < (1623 / 1423) ^ 4 ∧ ((1623 : ℝ) / 1423) ^ 4 < 1.70 := by
  constructor <;> norm_num

theorem annual_wood : (67 : ℝ) * 40 = 2680 := by norm_num

theorem weekly_glass_output :
    (335 : ℝ) = 67000 / 200 ∧ (446 : ℝ) < 67000 / 150 ∧ (67000 : ℝ) / 150 < 447 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

end WikiPhysics.ForestGlass
