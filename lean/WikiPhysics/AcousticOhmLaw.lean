import WikiPhysics.Basic

/-!
# Ohm's acoustic law (חוק אוהם האקוסטי)

**No experimental axiom.** The law is a statement about perception; the file checks the
arithmetic of the article's examples:
* the fundamental of a square wave carries `(4/π)²/2 = 8/π²` of its power: between 0.8105
  and 0.8107;
* the "missing fundamental": the harmonics 400, 600, 800 Hz have greatest common divisor
  200 Hz, the pitch that is heard; and 1000, 1200, 1400 Hz give 200 Hz as well;
* two signals with the same amplitude spectrum but different phases have different
  waveforms: `cos t + cos 2t` equals 2 at `t = 0`, while `cos t + sin 2t` equals 1 there
  (its maximum, ≈ 1.76, was found numerically, not in this file).
-/

namespace WikiPhysics.AcousticOhmLaw

open Real

theorem fundamental_fraction : (0.8105:ℝ) < 8 / π ^ 2 ∧ 8 / π ^ 2 < (0.8107:ℝ) := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hp : 0 < π ^ 2 := by positivity
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

theorem missing_fundamental : Nat.gcd (Nat.gcd 400 600) 800 = 200 ∧
    Nat.gcd (Nat.gcd 1000 1200) 1400 = 200 := by decide

theorem peak_cos : Real.cos 0 + Real.cos (2 * 0) = 2 := by simp; norm_num

theorem other_phase_at_zero : Real.cos 0 + Real.sin (2 * 0) = 1 := by simp

end WikiPhysics.AcousticOhmLaw
