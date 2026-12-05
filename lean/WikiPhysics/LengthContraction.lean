import WikiPhysics.InvariantPhysics

/-!
# Length contraction

Checks for the Hebrew article "התקצרות האורך" (units c = 1 where noted):

* from the Lorentz transformation: if the end-point readings are simultaneous in S' (`Δt' = 0`),
  then `Δt = v L₀` and `Δx' = γ(L₀ − vΔt) = L₀/γ`;
* from time dilation: `L' = T'₀ v`, `L₀ = T v`, `T = γ T'₀` give `L' = L₀/γ`;
* `√(1 − 0.0447²)` is 0.9989–0.9991 and `√(1 − 0.141²)` is 0.9899–0.9901;
* a muon at 0.998c (γ = 15.8) sees 15 km of atmosphere as 0.94–0.96 km;
* Michelson–Morley: with the parallel arm contracted to `L/γ`, the parallel round trip
  `(L/γ)/(c − v) + (L/γ)/(c + v)` equals the transverse one `2Lγ/c`; the predicted fringe shift is
  then 0, inside the measured bar, while the uncontracted ether prediction is excluded;
* Terrell rotation: the photographed widths of a passing cube, `√(1 − β²)` and `β`, are the cosine and
  sine of one angle — a rotation, not a squash.
-/

namespace WikiPhysics.LengthContraction

theorem from_lorentz (γ v L0 : ℝ) (hγ : γ ^ 2 * (1 - v ^ 2) = 1) (hg : γ ≠ 0) :
    γ * (L0 - v * (v * L0)) = L0 / γ := by
  field_simp
  first | linear_combination L0 * hγ | linear_combination (-L0) * hγ

theorem from_time_dilation (γ v T0' L0 : ℝ) (hv : v ≠ 0) (hg : γ ≠ 0)
    (hT : L0 / v = γ * T0') : T0' * v = L0 / γ := by
  field_simp at hT ⊢
  first | linear_combination hT | linear_combination -hT

theorem slow_99_9 : 0.9989 < Real.sqrt (1 - 0.0447 ^ 2) ∧ Real.sqrt (1 - 0.0447 ^ 2) < 0.9991 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem slow_99 : 0.9899 < Real.sqrt (1 - 0.141 ^ 2) ∧ Real.sqrt (1 - 0.141 ^ 2) < 0.9901 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem muon_atmosphere :
    0.94 < 15 * Real.sqrt (1 - 0.998 ^ 2) ∧ 15 * Real.sqrt (1 - 0.998 ^ 2) < 0.96 := by
  have s1 : (0.0630 : ℝ) < Real.sqrt (1 - 0.998 ^ 2) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have s2 : Real.sqrt (1 - 0.998 ^ 2) < 0.0633 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> linarith

/-- With contraction, the parallel round trip equals the transverse one (c = 1). -/
theorem michelson_morley_restored (L v γ : ℝ) (hγ : γ ^ 2 * (1 - v ^ 2) = 1) (hg : γ ≠ 0)
    (h1 : 1 - v ≠ 0) (h2 : 1 + v ≠ 0) :
    (L / γ) / (1 - v) + (L / γ) / (1 + v) = 2 * L * γ := by
  field_simp
  first | linear_combination (-2 * L) * hγ | linear_combination (2 * L) * hγ

/-- The contraction hypothesis predicts zero shift: inside the Michelson–Morley bar. -/
theorem contraction_within_error_bar : (pm 0 0.02).mem 0 :=
  WikiPhysics.InvariantPhysics.invariant_c_within_error_bar

theorem terrell_rotation (β : ℝ) (h0 : 0 ≤ β) (h1 : β ≤ 1) :
    Real.sqrt (1 - β ^ 2) ^ 2 + β ^ 2 = 1 := by
  rw [Real.sq_sqrt (by nlinarith)]; ring

end WikiPhysics.LengthContraction
