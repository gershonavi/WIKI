import WikiPhysics.Basic

/-!
# Luikov number (מספר ליקוב)

**No experimental axiom**: the scaling consequences of `Lu = a_m/a` are checked.

* `depth_ratio`: `√(a_m t)/√(a t) = √(a_m/a)` for `a, t > 0`;
* `time_ratio`: `(L²/a_m)/(L²/a) = 1/Lu`;
* `brick_example`: with `a = 5e-7`, `a_m = 5e-9`: `Lu = 0.01`, `√Lu = 0.1`,
  heating time `0.5·0.06²/a = 3600 s`, moisture time `3.6e5 s`;
* `lewis_reciprocal`: `Le · Lu = 1`.
-/

namespace WikiPhysics.LuikovNumber

theorem depth_ratio (a am t : ℝ) (ha : 0 < a) (ht : 0 < t) (ham : 0 ≤ am) :
    Real.sqrt (am * t) / Real.sqrt (a * t) = Real.sqrt (am / a) := by
  rw [← Real.sqrt_div' _ (by positivity : (0:ℝ) ≤ a * t)]
  congr 1
  field_simp

theorem time_ratio (L a am : ℝ) (hL : L ≠ 0) (ha : a ≠ 0) (ham : am ≠ 0) :
    (L ^ 2 / am) / (L ^ 2 / a) = 1 / (am / a) := by
  field_simp

theorem brick_example :
    (5e-9 : ℝ) / 5e-7 = 0.01 ∧ Real.sqrt (0.01 : ℝ) = 0.1 ∧
    (0.5 : ℝ) * 0.06 ^ 2 / 5e-7 = 3600 ∧ (0.5 : ℝ) * 0.06 ^ 2 / 5e-9 = 3.6e5 := by
  refine ⟨by norm_num, ?_, by norm_num, by norm_num⟩
  rw [show (0.01 : ℝ) = 0.1 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem lewis_reciprocal (a D : ℝ) (ha : a ≠ 0) (hD : D ≠ 0) : (a / D) * (D / a) = 1 := by
  field_simp

end WikiPhysics.LuikovNumber
