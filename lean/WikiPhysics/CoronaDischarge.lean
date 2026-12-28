import Mathlib

/-!
# Corona discharge — פריקת קורונה

* `avalanche`: N₀ e^{αx} has derivative α times itself, the avalanche equation dN = αN dx.
* `exponent_60`, `exponent_100`: Bp/E at 60 and 100 kV/cm.
* `field_decreases`: V/(r L) decreases with r.
* `peek_field`: Peek's formula at r = 1.5 cm lies between 37.3 and 37.4 kV/cm.
* `onset_voltage`: with 6.279 < ln(800/1.5) < 6.280 the onset voltage is 351 to 353 kV
  (the logarithm bounds are hypotheses of the theorem, obtained numerically outside Lean).
* `thick_wire_limit`: the correction factor exceeds 1, and is below 1.01 once √r > 30.1.
* `ionic_wind`: v² = E² ε₀/ρ lies between 1.35² and 1.37² for 5 kV/cm.
* `deutsch`: two equal plate sections in series multiply their penetrations.

No experimental axiom: Peek's constants 30 and 0.301 and Townsend's A and B are empirical fits quoted
without error bars, so they are inputs here.
-/

namespace WikiPhysics.CoronaDischarge

noncomputable section

open Real

theorem avalanche (N0 a x : ℝ) :
    HasDerivAt (fun x => N0 * Real.exp (a * x)) (a * (N0 * Real.exp (a * x))) x := by
  have h1 : HasDerivAt (fun x : ℝ => a * x) a x := by
    simpa using (hasDerivAt_id x).const_mul a
  have h2 := (h1.exp).const_mul N0
  convert h2 using 1
  ring

theorem exponent_60 : (4.62 : ℝ) < 365 * 760 / 60000 ∧ 365 * 760 / 60000 < (4.63 : ℝ) := by
  constructor <;> norm_num

theorem exponent_100 : (365 : ℝ) * 760 / 100000 = 2.774 := by norm_num

theorem field_decreases (V L r1 r2 : ℝ) (hV : 0 < V) (hL : 0 < L) (h1 : 0 < r1) (h : r1 < r2) :
    V / (r2 * L) < V / (r1 * L) := by
  apply div_lt_div_of_pos_left hV (by positivity)
  exact mul_lt_mul_of_pos_right h hL

theorem sqrt_bounds : (1.2247 : ℝ) < √1.5 ∧ √1.5 < (1.2248 : ℝ) := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- Peek's onset field in kV/cm for a smooth wire at normal density, radius r in cm -/
def Ec (r : ℝ) : ℝ := 30 * (1 + 0.301 / √r)

theorem peek_field : (37.37 : ℝ) < Ec 1.5 ∧ Ec 1.5 < (37.38 : ℝ) := by
  obtain ⟨a, b⟩ := sqrt_bounds
  have p : 0 < √(1.5 : ℝ) := by linarith
  have l : (0.24575 : ℝ) < 0.301 / √1.5 := by rw [lt_div_iff₀ p]; linarith
  have u : 0.301 / √1.5 < (0.24578 : ℝ) := by rw [div_lt_iff₀ p]; linarith
  unfold Ec
  constructor <;> linarith

theorem onset_voltage (L : ℝ) (h1 : (6.279 : ℝ) < L) (h2 : L < (6.280 : ℝ)) :
    (351 : ℝ) < Ec 1.5 * 1.5 * L ∧ Ec 1.5 * 1.5 * L < (353 : ℝ) := by
  obtain ⟨a, b⟩ := peek_field
  constructor <;> nlinarith

theorem thick_wire_limit (s : ℝ) (h : 30.1 < s) : 1 < 1 + 0.301 / s ∧ 1 + 0.301 / s < 1.01 := by
  have p : 0 < s := by linarith
  have a : 0 < 0.301 / s := by positivity
  have b : 0.301 / s < 0.01 := by rw [div_lt_iff₀ p]; linarith
  constructor <;> linarith

theorem ionic_wind : (1.35 : ℝ) ^ 2 < (5e5) ^ 2 * 8.854e-12 / 1.2 ∧
    (5e5 : ℝ) ^ 2 * 8.854e-12 / 1.2 < (1.37 : ℝ) ^ 2 := by constructor <;> norm_num

theorem deutsch (x y : ℝ) : Real.exp (-(x + y)) = Real.exp (-x) * Real.exp (-y) := by
  rw [← Real.exp_add]; congr 1; ring

/-- effective radius squared of a two-wire bundle, cm² -/
theorem bundle : (7.7 : ℝ) ^ 2 < 1.5 * 40 ∧ (1.5 : ℝ) * 40 < 7.8 ^ 2 := by constructor <;> norm_num

end

end WikiPhysics.CoronaDischarge
