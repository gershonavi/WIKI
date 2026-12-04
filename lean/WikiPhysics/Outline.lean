import WikiPhysics.Basic

/-!
# סקירת הפיזיקה (Outline of physics): which theory applies?

Compare the speed with c and the action with ħ = h/(2π).
-/

namespace WikiPhysics.Outline
open WikiPhysics

/-- Electron in the hydrogen ground state: v/c = α ≈ 1/137.036, so relativity is a small
correction (v/c < 0.0073). -/
theorem hydrogen_nonrelativistic : (1 : ℝ) / 137.036 < 0.0073 := by norm_num

/-- A thrown baseball: m = 0.145 kg, v = 40 m/s, distance 20 m. Its action is of order
m v L = 116 J s, more than 10³⁵ times h: classical mechanics is enough. -/
theorem baseball_classical : (1e35 : ℝ) * h < 0.145 * 40 * 20 := by
  unfold h; norm_num

/-- Cryogenics starts below −150 °C = 123.15 K = −238 °F. -/
theorem cryogenic_threshold : (-150 : ℝ) + 273.15 = 123.15 ∧ 1.8 * (-150 : ℝ) + 32 = -238 := by
  constructor <;> norm_num

end WikiPhysics.Outline
