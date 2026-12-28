import WikiPhysics.Basic

/-!
# Photovoltaics (פוטו-וולטאיקה)

* Diode equation of the cell: open-circuit voltage, and the maximum-power condition `(1+v)e^v = Jsc/J0 + 1`
  from the derivative of `V·J(V)`.
* The worked cell: 0.5474 V × 38.2 mA/cm² = 20.9 mW/cm².
* System numbers: yearly yield, capacity factor, panel area, degradation, learning curve,
  capital recovery factor (as the inverse of a geometric sum) and the cost per kWh.

**No experimental axiom**: the cell parameters, prices and sunshine are typical round values chosen for the
example, and no measured quantity is predicted.
-/

namespace WikiPhysics.Photovoltaics

open Real

noncomputable section

/-- current in units of `J0`; `v = qV/kT`, `a = Jsc/J0` -/
def J (a v : ℝ) : ℝ := a - (Real.exp v - 1)
theorem open_circuit (a : ℝ) (ha : 0 < a) : J a (Real.log (a + 1)) = 0 := by
  unfold J; rw [Real.exp_log (by linarith)]; ring
theorem power_derivative (a v : ℝ) :
    HasDerivAt (fun x => x * J a x) (a + 1 - (1 + v) * Real.exp v) v := by
  have h1 : HasDerivAt (fun x => J a x) (-Real.exp v) v := by
    unfold J
    have h := ((Real.hasDerivAt_exp v).sub_const 1).const_sub a
    simpa using h
  have h := (hasDerivAt_id v).mul h1
  convert h using 1
  unfold J; simp; ring
/-- a stationary point of the power satisfies `(1+v)e^v = a + 1` -/
theorem max_power (a v : ℝ) (h : a + 1 - (1 + v) * Real.exp v = 0) : (1 + v) * Real.exp v = a + 1 := by linarith

theorem cell_power : |(0.5474 : ℝ) * 38.2 - 20.9| < 0.02 ∧ |(20.9 : ℝ) / (0.627 * 40) - 0.833| < 0.001 := by
  constructor <;> rw [abs_lt] <;> constructor <;> norm_num
theorem reduced_voltage : |(0.5474 : ℝ) / 0.025693 - 21.3| < 0.01 := by rw [abs_lt]; constructor <;> norm_num
theorem hot_panel : (65 - 25) * (0.4 : ℝ) = 16 := by norm_num

theorem yearly : (2100 : ℝ) * 0.8 = 1680 ∧ |(1680 : ℝ) / 8766 - 0.19| < 0.002 := by
  refine ⟨by norm_num, ?_⟩; rw [abs_lt]; constructor <;> norm_num
theorem world_terawatt : |(1e12 : ℝ) * 8766 * 0.14 - 1.23e15| < 0.01e15 := by rw [abs_lt]; constructor <;> norm_num
/-- the published pairing 1 TW and 500 TWh would mean a capacity factor below 6 % -/
theorem inconsistent_pair : (500e12 : ℝ) / (1e12 * 8766) < 0.06 := by norm_num
theorem area : |(3e13 : ℝ) / (2100 * 0.8 * 0.2) - 8.93e10| < 0.01e10 := by rw [abs_lt]; constructor <;> norm_num
theorem degradation : |(0.992 : ℝ) ^ 25 - 0.818| < 0.001 := by rw [abs_lt]; constructor <;> norm_num
theorem learning : |(0.8 : ℝ) ^ 10 - 0.107| < 0.001 ∧ (2 : ℝ) ^ 10 = 1024 := by
  refine ⟨?_, by norm_num⟩; rw [abs_lt]; constructor <;> norm_num

/-- present value of `n` yearly payments: with `q = 1/(1+r)`, `r · Σ_{k=1}^n q^k = 1 − q^n` -/
theorem annuity (r : ℝ) (hr : 0 < r) (n : ℕ) :
    r * ∑ k ∈ Finset.range n, (1 / (1 + r)) ^ (k + 1) = 1 - (1 / (1 + r)) ^ n := by
  have h : (1 + r) ≠ 0 := by linarith
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    have e : r * (1 / (1 + r)) = 1 - 1 / (1 + r) := by field_simp; ring
    linear_combination ((1 / (1 + r)) ^ m) * e
def crf : ℝ := 0.06 / (1 - 1 / 1.06 ^ 25)
theorem crf_value : |crf - 0.0782| < 0.0001 := by unfold crf; rw [abs_lt]; constructor <;> norm_num
theorem cost : |(700 * (0.0782 : ℝ) + 12) / 1680 * 100 - 3.97| < 0.01 := by rw [abs_lt]; constructor <;> norm_num

end

end WikiPhysics.Photovoltaics
