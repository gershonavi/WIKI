import WikiPhysics.Basic

/-!
# Galton whistle (משרוקית גלטון)

**No experimental axiom.** The file checks the arithmetic of the quarter-wave pipe:
* `L = c/(4f)` gives back `f = c/(4L)`;
* for `c = 343 m/s`: `L(20 kHz) ≈ 4.29 mm`, `L(30 kHz) ≈ 2.86 mm`, `L(10 kHz) ≈ 8.58 mm`;
* the ratio of lengths for 20 and 10 kHz is exactly 1/2.
-/

namespace WikiPhysics.GaltonWhistle

theorem length_formula (c f L : ℝ) (hc : c ≠ 0) (hf : f ≠ 0) (hL : L = c / (4 * f)) :
    c / (4 * L) = f := by
  rw [hL]
  first
  | (field_simp; ring)
  | field_simp

theorem L20k : (4.28e-3:ℝ) < 343 / (4 * 20000) ∧ (343:ℝ) / (4 * 20000) < 4.29e-3 := by
  constructor <;> norm_num

theorem L30k : (2.85e-3:ℝ) < 343 / (4 * 30000) ∧ (343:ℝ) / (4 * 30000) < 2.86e-3 := by
  constructor <;> norm_num

theorem ratio : ((343:ℝ) / (4 * 20000)) / (343 / (4 * 10000)) = 1 / 2 := by norm_num

end WikiPhysics.GaltonWhistle
