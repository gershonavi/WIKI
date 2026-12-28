import WikiPhysics.Basic

/-!
# Hubbard model (מודל הבארד)

Two sites, two electrons, opposite spins: the block `[[0, −2t], [−2t, U]]`.
* `eigen`: `E = (U − √(U² + 16t²))/2` solves `E(E − U) = 4t²`; `singlet_lower`: it is negative for `t ≠ 0`;
* `exchange_bounds`: `−4t²/U ≤ E` for `U > 0` (the strong-coupling value is a bound); `example_8`: U = 8t gives −0.472.
Counting: `states_16`, `states_20`.

Experiment (axioms): exchange constants of La₂CuO₄, `J10 = 146.3 ± 4` meV and `J295 = 138.3 ± 4` meV
(Coldea et al., PRL 86, 5377, 2001; published errors). `expansion_within_error_bar_*`: `4t²/U − 24t⁴/U³` with the central
values of t and U from the same paper lies inside. These t and U were fitted to the same data, so this is a consistency check,
not an independent prediction.

Not checked: the reduction of the four states to the 2×2 block, the Lieb–Wu solution, the two-dimensional model.
-/

namespace WikiPhysics.HubbardModel

noncomputable section

open Real

def ES (t U : ℝ) : ℝ := (U - √(U ^ 2 + 16 * t ^ 2)) / 2

theorem eigen (t U : ℝ) : ES t U * (ES t U - U) = 4 * t ^ 2 := by
  have h : √(U ^ 2 + 16 * t ^ 2) ^ 2 = U ^ 2 + 16 * t ^ 2 := Real.sq_sqrt (by positivity)
  unfold ES
  have e : (U - √(U ^ 2 + 16 * t ^ 2)) / 2 * ((U - √(U ^ 2 + 16 * t ^ 2)) / 2 - U)
      = (√(U ^ 2 + 16 * t ^ 2) ^ 2 - U ^ 2) / 4 := by ring
  rw [e, h]; ring

theorem singlet_lower (t U : ℝ) (ht : t ≠ 0) (hU : 0 ≤ U) : ES t U < 0 := by
  have h2 : 0 < t ^ 2 := by positivity
  have h : U < √(U ^ 2 + 16 * t ^ 2) := by
    rw [Real.lt_sqrt hU]; linarith
  unfold ES; linarith

theorem exchange_bounds (t U : ℝ) (hU : 0 < U) : -(4 * t ^ 2 / U) ≤ ES t U := by
  have h : √(U ^ 2 + 16 * t ^ 2) ≤ U + 8 * t ^ 2 / U := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have : (U + 8 * t ^ 2 / U) ^ 2 = U ^ 2 + 16 * t ^ 2 + (8 * t ^ 2 / U) ^ 2 := by
      field_simp
      try ring
    rw [this]
    have : 0 ≤ (8 * t ^ 2 / U) ^ 2 := by positivity
    linarith
  have e : 8 * t ^ 2 / U = 2 * (4 * t ^ 2 / U) := by ring
  unfold ES
  rw [e] at h
  linarith

theorem example_8 : (-0.473 : ℝ) < ES 1 8 ∧ ES 1 8 < (-0.472 : ℝ) := by
  have a : (8.944 : ℝ) < √(8 ^ 2 + 16 * 1 ^ 2) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have b : √(8 ^ 2 + 16 * 1 ^ 2) < (8.945 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  unfold ES
  constructor <;> linarith

theorem states_16 : Nat.choose 16 8 ^ 2 = 165636900 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; norm_num [Nat.factorial]
theorem states_20 : Nat.choose 20 10 ^ 2 = 34134779536 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; norm_num [Nat.factorial]

axiom J10 : ℝ
axiom J10_bar : (pm 146.3 4).mem J10
axiom J295 : ℝ
axiom J295_bar : (pm 138.3 4).mem J295

/-- meV, with `t` and `U` in eV -/
def expansion (t U : ℝ) : ℝ := (4 * t ^ 2 / U - 24 * t ^ 4 / U ^ 3) * 1000

theorem expansion_within_error_bar_10 : (pm 146.3 4).mem (expansion 0.30 2.2) := by
  unfold expansion; constructor <;> norm_num

theorem expansion_within_error_bar_295 : (pm 138.3 4).mem (expansion 0.33 2.9) := by
  unfold expansion; constructor <;> norm_num

end

end WikiPhysics.HubbardModel
