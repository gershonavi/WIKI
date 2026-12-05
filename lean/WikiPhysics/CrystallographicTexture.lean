import WikiPhysics.Basic

/-!
# טקסטורה גבישית — why orientation matters

* Directional Young's modulus of a cubic crystal:
  `1/E(n) = S₁₁ − 2(S₁₁ − S₁₂ − S₄₄/2)·J(n)`, `J = n₁²n₂² + n₂²n₃² + n₃²n₁²`.
* For a unit vector, `0 ≤ J ≤ 1/3`; `J = 0` along ⟨100⟩, `J = 1/3` along ⟨111⟩.
* Iron (`S₁₁ = 7.67`, `S₁₂ = −2.83`, `S₄₄ = 8.57` TPa⁻¹): `E⟨100⟩ ≈ 130 GPa`, `E⟨111⟩ ≈ 284 GPa`,
  so a strongly textured sheet can be more than twice as stiff in one direction as in another.
* Stereographic projection: a pole at angle `χ` from the centre is drawn at radius `tan(χ/2)`;
  the equator (`χ = 90°`) maps to the unit circle.
-/

namespace WikiPhysics.CrystallographicTexture
open WikiPhysics

/-- Orientation factor. -/
def J (a b c : ℝ) : ℝ := (a * b) ^ 2 + (b * c) ^ 2 + (c * a) ^ 2

theorem J_nonneg (a b c : ℝ) : 0 ≤ J a b c := by unfold J; positivity

/-- For a unit vector, `J ≤ 1/3`. -/
theorem J_le_third (a b c : ℝ) (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) : J a b c ≤ 1 / 3 := by
  unfold J
  have key : 3 * ((a * b) ^ 2 + (b * c) ^ 2 + (c * a) ^ 2) ≤ (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 := by
    nlinarith [sq_nonneg (a ^ 2 - b ^ 2), sq_nonneg (b ^ 2 - c ^ 2), sq_nonneg (c ^ 2 - a ^ 2)]
  rw [h] at key; linarith

theorem J_100 : J 1 0 0 = 0 := by unfold J; norm_num
theorem J_111 (s : ℝ) (hs : s ^ 2 = 1 / 3) : J s s s = 1 / 3 := by
  unfold J
  have : (s * s) ^ 2 = (s ^ 2) ^ 2 := by ring
  rw [this, hs]; norm_num

/-- Iron: `E⟨100⟩ = 1000/S₁₁` GPa. -/
theorem iron_E100 : (130.3 : ℝ) < 1000 / 7.67 ∧ 1000 / 7.67 < (130.4 : ℝ) := by
  constructor <;> norm_num

/-- Iron: `E⟨111⟩ = 1000/(S₁₁ − (2/3)(S₁₁ − S₁₂ − S₄₄/2))` GPa. -/
theorem iron_E111 :
    (283.5 : ℝ) < 1000 / (7.67 - 2 / 3 * (7.67 - (-2.83) - 8.57 / 2)) ∧
    1000 / (7.67 - 2 / 3 * (7.67 - (-2.83) - 8.57 / 2)) < (283.6 : ℝ) := by
  constructor <;> norm_num

/-- Anisotropy ratio greater than 2. -/
theorem iron_ratio : 2 < (1000 / (7.67 - 2 / 3 * (7.67 - (-2.83) - 8.57 / 2))) / (1000 / 7.67 : ℝ) := by
  norm_num

/-- Stereographic projection of the equator. -/
theorem stereo_equator : Real.tan ((Real.pi / 2) / 2) = 1 := by
  rw [show (Real.pi / 2) / 2 = Real.pi / 4 by ring, Real.tan_pi_div_four]

end WikiPhysics.CrystallographicTexture
