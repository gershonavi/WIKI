import Mathlib

/-!
# Transactional interpretation — הפרשנות הטרנזקציונית

* `time_reversal`: if the second time derivative of φ at -t is known, φ(x, -t) has the same one, so a
  second-order wave equation keeps both solutions (stated for one twice-differentiable function of time).
* `cancel_outside`, `reinforce_inside`: ½ - ½ = 0 and ½ + ½ = 1 as waves, for every phase.
* `echo`: ψ ψ* is the real number |ψ|²; `polarizer`: the echoes of a photon at 60° are 1/4 and 3/4;
  `echoes_sum`; `three_polarizers`: 1/4, against 0 without the middle one.
* `chsh`: the four angles give 2√2. `local_bound`: for answers ±1 the combination is at most 2.
* `aspect_excludes_local`: the measured S violates that bound; `aspect_within_error_bar`: the prediction
  corrected for the apparatus, 2.70, lies inside the bar of the measurement; `quantum_ceiling`.
* `maudlin`: the weights in Maudlin's scenario.

Experimental axiom: S = 2.697 ± 0.015 (Aspect, Grangier, Roger 1982, published bar, from memory). The
prediction 2.70 ± 0.05 for real polarizers is also quoted from that paper.
Nothing here tests the interpretation itself: all interpretations give the same numbers.
-/

namespace WikiPhysics.TransactionalInterpretation

noncomputable section

open Real

theorem time_reversal (f f' : ℝ → ℝ) (a t : ℝ) (h1 : ∀ s, HasDerivAt f (f' s) s)
    (h2 : HasDerivAt f' a (-t)) :
    HasDerivAt (fun s => f (-s)) (-f' (-t)) t ∧ HasDerivAt (fun s => -f' (-s)) a t := by
  constructor
  · have h := (h1 (-t)).comp t (hasDerivAt_neg t)
    simpa using h
  · have h := (h2.comp t (hasDerivAt_neg t)).neg
    simpa using h

theorem cancel_outside (p : ℝ) : 1 / 2 * Real.cos p + 1 / 2 * Real.cos (p + π) = 0 := by
  rw [Real.cos_add_pi]; ring

theorem reinforce_inside (p : ℝ) : 1 / 2 * Real.cos p + 1 / 2 * Real.cos p = Real.cos p := by ring

theorem echo (a b : ℝ) : (⟨a, b⟩ : ℂ) * (starRingEnd ℂ) ⟨a, b⟩ = ((a ^ 2 + b ^ 2 : ℝ) : ℂ) := by
  have e : a * a + b * b = a ^ 2 + b ^ 2 := by ring
  rw [Complex.mul_conj, Complex.normSq_mk, e]

theorem polarizer : Real.cos (π / 3) ^ 2 = 1 / 4 ∧ Real.sin (π / 3) ^ 2 = 3 / 4 := by
  constructor
  · rw [Real.cos_pi_div_three]; norm_num
  · have h := Real.sin_sq_add_cos_sq (π / 3)
    rw [Real.cos_pi_div_three] at h
    linarith

theorem echoes_sum (x : ℝ) : Real.cos x ^ 2 + Real.sin x ^ 2 = 1 := Real.cos_sq_add_sin_sq x

theorem three_polarizers : (Real.cos (π / 4) * Real.cos (π / 4)) ^ 2 = 1 / 4 ∧
    Real.cos (π / 2) ^ 2 = 0 := by
  constructor
  · rw [Real.cos_pi_div_four]
    have h : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have e : Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) = 1 / 2 := by linear_combination h / 4
    rw [e]; norm_num
  · rw [Real.cos_pi_div_two]; norm_num

/-- correlation of polarization-entangled photons; d is the angle between the analysers -/
def E (d : ℝ) : ℝ := Real.cos (2 * d)

theorem chsh : E (π / 8) - E (3 * π / 8) + E (π / 8) + E (π / 8) = 2 * Real.sqrt 2 := by
  unfold E
  have e1 : 2 * (π / 8) = π / 4 := by ring
  have e2 : 2 * (3 * π / 8) = π - π / 4 := by ring
  rw [e1, e2, Real.cos_pi_sub, Real.cos_pi_div_four]
  ring

/-- ready-made answers: each of a, a', b, b' is +1 or -1 -/
theorem local_bound (a a' b b' : ℝ) (ha : a = 1 ∨ a = -1) (ha' : a' = 1 ∨ a' = -1)
    (hb : b = 1 ∨ b = -1) (hb' : b' = 1 ∨ b' = -1) :
    |a * b - a * b' + a' * b + a' * b'| ≤ 2 := by
  rcases ha with rfl | rfl <;> rcases ha' with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hb' with rfl | rfl <;> rw [abs_le] <;> constructor <;> norm_num

axiom S : ℝ
/-- measured CHSH value; published bar -/
axiom S_bar : |S - 2.697| ≤ 0.015

theorem aspect_excludes_local : 2 < S := by
  have b := abs_le.mp S_bar
  linarith [b.1]

theorem aspect_within_error_bar : |(2.70 : ℝ) - 2.697| ≤ 0.015 := by
  rw [abs_le]; constructor <;> norm_num

theorem quantum_ceiling : S < 2 * Real.sqrt 2 := by
  have b := abs_le.mp S_bar
  have l : (1.414 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith [b.2]

/-- A absorbs with weight 1/2; if it does not, B absorbs with certainty -/
theorem maudlin : (1 : ℝ) / 2 + (1 - 1 / 2) * 1 = 1 := by norm_num

end

end WikiPhysics.TransactionalInterpretation
