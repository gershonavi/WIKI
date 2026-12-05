import WikiPhysics.Basic

/-!
# קוסמוס — numbers from the history of the idea

* Aristarchus: at half Moon the Earth–Moon–Sun angle is 90°; he measured the Moon–Earth–Sun
  angle as 87°, so `ES/EM = 1/cos 87° = 1/sin 3°`, between 19 and 20.
* Modern value: `1.496·10⁸ km / 384 400 km ≈ 389`.
* The "Indian speed of light" (4404 yojanas per nimesha, with 1 yojana ≈ 9 miles and
  1 nimesha = 16/75 s) is about 186 000 miles/s.
-/

namespace WikiPhysics.Cosmos
open WikiPhysics

/-- `sin 3° = sin(π/60)` lies between 1/20 and 1/19. -/
theorem sin_three_deg : 1 / 20 < Real.sin (Real.pi / 60) ∧ Real.sin (Real.pi / 60) < 1 / 19 := by
  have hp1 := Real.pi_gt_d2
  have hp2 := Real.pi_lt_d2
  have hx : 0 < Real.pi / 60 := by positivity
  constructor
  · have h := Real.sin_gt_sub_cube hx (by linarith)
    have h3 : (Real.pi / 60) ^ 3 ≤ (3.15 / 60) ^ 3 :=
      pow_le_pow_left₀ hx.le (by linarith) 3
    have : (1 : ℝ) / 20 < Real.pi / 60 - (Real.pi / 60) ^ 3 / 4 := by norm_num at h3 ⊢; linarith
    linarith
  · have h := Real.sin_lt hx
    linarith

/-- Hence Aristarchus' ratio `1/sin 3°` is between 19 and 20. -/
theorem aristarchus_ratio : 19 < 1 / Real.sin (Real.pi / 60) ∧ 1 / Real.sin (Real.pi / 60) < 20 := by
  obtain ⟨h1, h2⟩ := sin_three_deg
  have hs : 0 < Real.sin (Real.pi / 60) := by linarith
  constructor
  · rw [lt_div_iff₀ hs]; linarith
  · rw [div_lt_iff₀ hs]; linarith

/-- The true ratio is about 389. -/
theorem true_ratio : (389 : ℝ) < 1.496e8 / 384400 ∧ 1.496e8 / 384400 < (390 : ℝ) := by
  constructor <;> norm_num

/-- 4404 yojanas per nimesha ≈ 186 000 miles per second. -/
theorem vedic_light : (185000 : ℝ) < 4404 * 9 / (16 / 75) ∧ 4404 * 9 / (16 / 75) < (187000 : ℝ) := by
  constructor <;> norm_num

end WikiPhysics.Cosmos
