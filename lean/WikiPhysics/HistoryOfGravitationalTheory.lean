import WikiPhysics.Basic

/-!
# History of gravitational theory — the weak equivalence principle

* Experimental axiom: Eötvös parameter for titanium vs platinum from MICROSCOPE (2022),
  η = (−1.5 ± 2.7) × 10⁻¹⁵ (statistical 2.3 and systematic 1.5 combined in quadrature).
* Prediction of the equivalence principle (and of general relativity): η = 0, inside the bar.
* Excluded: the Aristotelian reading of fall (time inversely proportional to weight; for a 10:1 weight
  ratio the accelerations differ by a factor 10, |η| ≈ 1.6), and a violation at the 10⁻⁹ level such as the
  1986 "fifth force" reanalysis of the Eötvös data suggested.
* Worked numbers: Kepler's third law implies the inverse-square law for circular orbits;
  Halley's comet a = T^(2/3); Stevin's 30-foot drop.
-/

namespace WikiPhysics.HistoryOfGravitationalTheory

axiom eta : ℝ
axiom eta_measured : (pm (-1.5e-15) 2.7e-15).mem eta

theorem equivalence_within_error_bar : (pm (-1.5e-15) 2.7e-15).mem (0 : ℝ) := by
  constructor <;> norm_num

/-- Aristotle: accelerations in the ratio 10 : 1 give η = 2 (10 − 1)/(10 + 1). -/
theorem aristotle_excluded : ¬ (pm (-1.5e-15) 2.7e-15).mem (2 * (10 - 1) / (10 + 1) : ℝ) := by
  rintro ⟨_, h⟩; norm_num at h

theorem fifth_force_scale_excluded : ¬ (pm (-1.5e-15) 2.7e-15).mem (1e-9 : ℝ) := by
  rintro ⟨_, h⟩; norm_num at h

/-- The measured |η| is below 4.2·10⁻¹⁵, an improvement on Newton's 10⁻³ by more than 2·10¹¹. -/
theorem bound : |eta| < 4.2e-15 ∧ (1e-3 : ℝ) / 4.2e-15 > 2e11 := by
  obtain ⟨h1, h2⟩ := eta_measured
  change (-1.5e-15:ℝ) - 2.7e-15 ≤ eta at h1
  change eta ≤ (-1.5e-15:ℝ) + 2.7e-15 at h2
  refine ⟨?_, by norm_num⟩
  rw [abs_lt]; constructor <;> linarith

/-- Kepler III ⇒ inverse square: with T² = k r³, the centripetal acceleration 4π² r / T² equals
(4π²/k) / r². -/
theorem kepler_inverse_square (k r T : ℝ) (hk : 0 < k) (hr : 0 < r) (hT : T ^ 2 = k * r ^ 3) :
    4 * Real.pi ^ 2 * r / T ^ 2 = (4 * Real.pi ^ 2 / k) / r ^ 2 := by
  rw [hT]
  have : r ≠ 0 := ne_of_gt hr
  have : k ≠ 0 := ne_of_gt hk
  field_simp
  ring

/-- Halley: a = 75.3^(2/3) AU lies between 17.8 and 17.9 (checked as a³ against T²). -/
theorem halley : (17.8 : ℝ) ^ 3 < 75.3 ^ 2 ∧ (75.3 : ℝ) ^ 2 < 17.9 ^ 3 := by
  constructor <;> norm_num

/-- Stevin: a fall of 30 ft = 9.144 m takes √(2·9.144/9.81) s, between 1.36 and 1.37 s. -/
theorem stevin : (1.36 : ℝ) < Real.sqrt (2 * 9.144 / 9.81) ∧ Real.sqrt (2 * 9.144 / 9.81) < 1.37 := by
  constructor
  · apply Real.lt_sqrt_of_sq_lt; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

end WikiPhysics.HistoryOfGravitationalTheory
