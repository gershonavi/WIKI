import WikiPhysics.Basic

/-!
# Lambda point (נקודת למדא)

Exact statements:
* `scaling`: `k T/ξ³` with `ξ ~ t^{-ν}` differentiated twice gives the exponent `3ν - 2`, i.e. `α = 2 - 3ν`
  (stated for the exponents); `finite_peak`: for `α < 0` the singular part tends to a finite value;
* worked numbers: boiling under 10 cm of liquid, smearing by gravity, the ideal Bose gas estimate (cube of the
  condensation condition).

Experiment (axiom, published error): `al`: α = -0.0127 ± 0.0003 (Lipa et al. 2003).
Computed input (axiom, published error): `nu`: ν = 0.67169 ± 0.00007 (Monte Carlo, quoted by Chester et al. 2020).
* `disagreement_outside_error_bar`: `2 - 3ν` is **outside** the measured bar for every ν in its own bar.
  This is an open disagreement, not an agreement.
The slope of the lambda line (-0.0088 K/atm) and the latent heat (90 J/mol) are rounded values from memory.
-/

namespace WikiPhysics.LambdaPoint

noncomputable section

axiom al : ℝ
axiom al_bar : (pm (-0.0127) 0.0003).mem al
axiom nu : ℝ
axiom nu_bar : (pm 0.67169 0.00007).mem nu

theorem scaling (ν α : ℝ) (h : -α = 3 * ν - 2) : α = 2 - 3 * ν := by linarith

theorem disagreement_outside_error_bar : 2 - 3 * nu < al - 0.0018 := by
  have a : (0.67169 : ℝ) - 0.00007 ≤ nu := nu_bar.1
  have b : (-0.0127 : ℝ) - 0.0003 ≤ al := al_bar.1
  linarith

theorem negative_exponent : al < 0 := by
  have b : al ≤ (-0.0127 : ℝ) + 0.0003 := al_bar.2
  linarith

/-- `t^{-α}` with `-α = a > 0` tends to 0 at the transition: the peak is finite -/
theorem finite_peak (a A B : ℝ) (ha : 0 < a) :
    Filter.Tendsto (fun t : ℝ => A * t ^ a + B) (nhds 0) (nhds B) := by
  have h1 : ContinuousAt (fun t : ℝ => A * t ^ a + B) 0 := by
    apply ContinuousAt.add
    · exact continuousAt_const.mul (Real.continuousAt_rpow_const 0 a (Or.inr ha.le))
    · exact continuousAt_const
  have h2 : A * (0 : ℝ) ^ a + B = B := by
    rw [Real.zero_rpow ha.ne']; ring
  have h3 : Filter.Tendsto (fun t : ℝ => A * t ^ a + B) (nhds 0) (nhds (A * (0 : ℝ) ^ a + B)) := h1
  rw [h2] at h3
  exact h3

theorem boiling : (0.0124 : ℝ) < 146 * 9.8 * 0.1 / (90 * 5042 / (8.314 * 2.1768 ^ 2)) ∧
    146 * 9.8 * 0.1 / (90 * 5042 / (8.314 * 2.1768 ^ 2)) < (0.0125 : ℝ) := by norm_num

theorem gravity : (1.2e-6 : ℝ) < 146 * 9.8 * 0.01 / 101325 * 0.0088 ∧
    (146 * 9.8 * 0.01 / 101325 * 0.0088 : ℝ) < (1.3e-6 : ℝ) := by norm_num

/-- `(2π m k T₀ / h²)³ = (n/2.612)²`: the ideal-gas temperature lies between 3.1 and 3.2 K -/
def side (T : ℝ) : ℝ := (6.6464731e-27 * kB * T / h ^ 2) ^ 3

theorem bose : (2 * 3.1416) ^ 3 * side 3.1 < (146.2 / 6.6464731e-27 / 2.612) ^ 2 ∧
    (146.2 / 6.6464731e-27 / 2.612) ^ 2 < (2 * 3.1415) ^ 3 * side 3.2 := by
  unfold side kB h; constructor <;> norm_num

end

end WikiPhysics.LambdaPoint
