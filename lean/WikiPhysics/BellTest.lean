import WikiPhysics.Basic

/-!
# ניסוי בל — the CHSH bound, the quantum violation, and the experiments

* For pre-assigned outcomes `A, A', B, B' ∈ {±1}`, `|AB − AB' + A'B + A'B'| = 2`; averaging
  over any distribution of hidden variables keeps `|S| ≤ 2`.
* Quantum mechanics with `E = cos 2θ` at the Bell angles gives `S = 2√2 ≈ 2.83`.
* Detection-efficiency thresholds: `2/(1+√2) = 2√2 − 2 ≈ 0.828`, Eberhard's `2/3`, and `(√5−1)/2 ≈ 0.618`.
* Measured values (axioms with error bars) lie above 2.
-/

namespace WikiPhysics.BellTest
open WikiPhysics

/-- One run with pre-assigned outcomes: the CHSH combination is exactly ±2. -/
theorem chsh_single (A A' B B' : ℝ) (hA : A = 1 ∨ A = -1) (hA' : A' = 1 ∨ A' = -1)
    (hB : B = 1 ∨ B = -1) (hB' : B' = 1 ∨ B' = -1) :
    |A * B - A * B' + A' * B + A' * B'| = 2 := by
  rcases hA with rfl | rfl <;> rcases hA' with rfl | rfl <;> rcases hB with rfl | rfl <;>
    rcases hB' with rfl | rfl <;> norm_num

/-- Averaging (with any probability weights) cannot leave the interval [−2, 2]. -/
theorem chsh_average {n : ℕ} (p s : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
    (hs : ∀ i, |s i| ≤ 2) : |∑ i, p i * s i| ≤ 2 := by
  calc |∑ i, p i * s i| ≤ ∑ i, |p i * s i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, p i * |s i| := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [abs_mul, abs_of_nonneg (hp i)]
    _ ≤ ∑ i, p i * 2 := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hs i) (hp i))
    _ = 2 := by rw [← Finset.sum_mul, h1, one_mul]

/-- `cos(3π/4) = −√2/2`. -/
theorem cos_three_pi_div_four : Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
  have : 3 * Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
  rw [this, Real.cos_pi_sub, Real.cos_pi_div_four]

/-- Quantum prediction at the Bell angles a = 0, b = 22.5°, a' = 45°, b' = 67.5°:
`S = cos(−π/4) − cos(−3π/4) + cos(π/4) + cos(−π/4) = 2√2`. -/
theorem quantum_S :
    Real.cos (2 * (0 - Real.pi / 8)) - Real.cos (2 * (0 - 3 * Real.pi / 8)) +
      Real.cos (2 * (Real.pi / 4 - Real.pi / 8)) + Real.cos (2 * (Real.pi / 4 - 3 * Real.pi / 8))
      = 2 * Real.sqrt 2 := by
  have e1 : 2 * (0 - Real.pi / 8) = -(Real.pi / 4) := by ring
  have e2 : 2 * (0 - 3 * Real.pi / 8) = -(3 * Real.pi / 4) := by ring
  have e3 : 2 * (Real.pi / 4 - Real.pi / 8) = Real.pi / 4 := by ring
  have e4 : 2 * (Real.pi / 4 - 3 * Real.pi / 8) = -(Real.pi / 4) := by ring
  rw [e1, e2, e3, e4, Real.cos_neg, Real.cos_neg, cos_three_pi_div_four, Real.cos_pi_div_four]
  ring

theorem sqrt2_bounds : 1.4142 < Real.sqrt 2 ∧ Real.sqrt 2 < 1.4143 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- `2√2` exceeds the local bound 2 (by about 41%). -/
theorem quantum_violates : 2 < 2 * Real.sqrt 2 ∧ 2.828 < 2 * Real.sqrt 2 := by
  obtain ⟨h1, _⟩ := sqrt2_bounds
  constructor <;> linarith

/-- Garg–Mermin threshold `2/(1+√2) = 2√2 − 2 ≈ 0.828`. -/
theorem garg_mermin : 2 / (1 + Real.sqrt 2) = 2 * Real.sqrt 2 - 2 := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < 1 + Real.sqrt 2 := by positivity
  rw [div_eq_iff hpos.ne']
  nlinarith

theorem garg_mermin_value : 0.828 < 2 * Real.sqrt 2 - 2 ∧ 2 * Real.sqrt 2 - 2 < 0.829 := by
  obtain ⟨h1, h2⟩ := sqrt2_bounds
  constructor <;> linarith

/-- Eberhard's threshold 2/3 and the four-setting threshold (√5 − 1)/2 are lower than 0.828. -/
theorem eberhard_lower : (2 / 3 : ℝ) < 0.828 := by norm_num

theorem golden_threshold : 0.618 < (Real.sqrt 5 - 1) / 2 ∧ (Real.sqrt 5 - 1) / 2 < 0.6181 := by
  have a : 2.236 < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have b : Real.sqrt 5 < 2.2362 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> linarith

/-! ### Measured values (axioms with error bars) -/

/-- Weihs et al. 1998 (Innsbruck): `S = 2.73 ± 0.02`. -/
axiom S_weihs : ℝ
axiom S_weihs_bar : (pm 2.73 0.02).mem S_weihs

/-- Hensen et al. 2015 (Delft): `S = 2.42 ± 0.20`. -/
axiom S_hensen : ℝ
axiom S_hensen_bar : (pm 2.42 0.20).mem S_hensen

/-- Rosenfeld et al. 2017 (Munich): `S = 2.221 ± 0.033`. -/
axiom S_rosenfeld : ℝ
axiom S_rosenfeld_bar : (pm 2.221 0.033).mem S_rosenfeld

/-- Each measured S lies above the local bound, and below the quantum maximum. -/
theorem measured_violate :
    2 < S_weihs ∧ 2 < S_hensen ∧ 2 < S_rosenfeld ∧
    S_weihs < 2 * Real.sqrt 2 ∧ S_hensen < 2 * Real.sqrt 2 ∧ S_rosenfeld < 2 * Real.sqrt 2 := by
  obtain ⟨w1, w2⟩ := S_weihs_bar
  obtain ⟨h1, h2⟩ := S_hensen_bar
  obtain ⟨r1, r2⟩ := S_rosenfeld_bar
  obtain ⟨q, _⟩ := sqrt2_bounds
  simp only [pm] at *
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- Distance from the local bound in units of the error: Weihs > 30σ, Rosenfeld ≈ 6.7σ. -/
theorem sigmas : 30 < (2.73 - 2 : ℝ) / 0.02 ∧ 6.6 < (2.221 - 2 : ℝ) / 0.033 := by
  constructor <;> norm_num

/-- Light travel times (μs) over the separations: 1.3 km (Delft), 18 km (Salart), 144 km (Scheidl). -/
theorem light_times :
    4.3 < 1300 / c * 1e6 ∧ 1300 / c * 1e6 < 4.4 ∧
    60 < 18000 / c * 1e6 ∧ 18000 / c * 1e6 < 61 ∧
    480 < 144000 / c * 1e6 ∧ 144000 / c * 1e6 < 481 := by
  unfold c
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

end WikiPhysics.BellTest
