import WikiPhysics.Basic

/-!
# מחולל קוקרופט–וולטון

* No-load output of an N-stage ladder: each stage adds `2V_p`, so `V_o = 2 N V_p`
  (proved by induction on the number of stages).
* Under a load current `I` (drive frequency `f`, stage capacitance `C`):
  drop `ΔV = (I/fC)(2N³/3 + N²/2 − N/6)` and ripple `δV = (I/fC) N(N+1)/2`;
  example numbers, and the stage count that maximizes the output.
* The 1932 reaction `p + ⁷Li → 2 ⁴He`: `Q ≈ 17.35 MeV` from atomic masses.
-/

namespace WikiPhysics.CockcroftWalton
open WikiPhysics

/-- Output after `n` stages, defined recursively: each stage adds twice the peak input voltage. -/
def vout (Vp : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => vout Vp n + 2 * Vp

theorem vout_formula (Vp : ℝ) (n : ℕ) : vout Vp n = 2 * n * Vp := by
  induction n with
  | zero => simp [vout]
  | succ k ih => simp only [vout, ih]; push_cast; ring

/-- Voltage drop and ripple formulas (the bracket in units of `I/(fC)`). -/
noncomputable def drop (k : ℝ) (N : ℝ) : ℝ := k * (2 * N ^ 3 / 3 + N ^ 2 / 2 - N / 6)
noncomputable def ripple (k : ℝ) (N : ℝ) : ℝ := k * (N * (N + 1) / 2)

/-- Example: `V_p = 10 kV`, `I = 5 mA`, `f = 1 kHz`, `C = 0.1 μF` → `k = I/(fC) = 50 V`.
With N = 14: no-load 280 kV, drop 96 250 V, output ≈ 184 kV; ripple 5.25 kV. -/
theorem example_14 : (5e-3 : ℝ) / (1e3 * 1e-7) = 50 ∧
    drop 50 14 = 96250 ∧ 2 * 14 * 10000 - drop 50 14 = 183750 ∧ ripple 50 14 = 5250 := by
  unfold drop ripple; refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-- N = 14 beats its neighbours 13 and 15 for that example (the output is maximal there). -/
theorem best_stage :
    2 * 13 * 10000 - drop 50 13 < 2 * 14 * 10000 - drop 50 14 ∧
    2 * 15 * 10000 - drop 50 15 < 2 * 14 * 10000 - drop 50 14 := by
  unfold drop; constructor <;> norm_num

/-- Atomic masses (u), measured. -/
def mH : ℝ := 1.00782503
def mLi7 : ℝ := 7.01600344
def mHe4 : ℝ := 4.00260325
def uMeV : ℝ := 931.49410242

/-- `Q = (m_H + m_Li7 − 2 m_He4) c²` between 17.34 and 17.35 MeV. -/
theorem lithium_Q : 17.34 < (mH + mLi7 - 2 * mHe4) * uMeV ∧ (mH + mLi7 - 2 * mHe4) * uMeV < 17.35 := by
  unfold mH mLi7 mHe4 uMeV; constructor <;> norm_num

/-- Each alpha particle carries about half: 8.67 MeV (plus half the small proton energy). -/
theorem alpha_energy : (17.347 : ℝ) / 2 = 8.6735 := by norm_num

end WikiPhysics.CockcroftWalton
