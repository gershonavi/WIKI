import WikiPhysics.Basic

/-!
# שונות קוסמית — counting modes on the sky

* A Gaussian variable with variance `C` has `E[a⁴] = 3C²`, so `Var(a²) = 2C²`; averaging the
  `2ℓ+1` independent `|a_ℓm|²` gives `Var(Ĉ_ℓ)/C_ℓ² = 2/(2ℓ+1)`.
* Quadrupole (`ℓ = 2`): relative uncertainty `√(2/5) ≈ 0.632`.
* 1 % accuracy on a single `C_ℓ` needs `2/(2ℓ+1) ≤ 10⁻⁴`, i.e. `ℓ ≥ 10 000`.
* Number of modes from `ℓ = 0` to `L`: `Σ (2ℓ+1) = (L+1)²`.
* Partial sky (fraction `f`): variance grows by `1/f`; `f = 0.8` → ×1.25.
-/

namespace WikiPhysics.CosmicVariance
open WikiPhysics

/-- `Var(a²) = E[a⁴] − (E[a²])² = 3C² − C² = 2C²`; dividing by the `n` independent modes. -/
theorem var_mean_of_squares (C n : ℝ) (hn : n ≠ 0) (hC : C ≠ 0) :
    ((3 * C ^ 2 - C ^ 2) / n) / C ^ 2 = 2 / n := by
  field_simp <;> ring

/-- Relative cosmic variance of `C_ℓ`. -/
noncomputable def relVar (l : ℝ) : ℝ := 2 / (2 * l + 1)

theorem quadrupole_relVar : relVar 2 = 2 / 5 := by unfold relVar; norm_num

theorem quadrupole_sigma : (0.632 : ℝ) < Real.sqrt (2 / 5) ∧ Real.sqrt (2 / 5) < 0.633 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- `relVar` decreases with `ℓ`. -/
theorem relVar_anti (l m : ℝ) (hl : 0 ≤ l) (hlm : l < m) : relVar m < relVar l := by
  unfold relVar
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  linarith

/-- 1 % precision needs `ℓ ≥ 10⁴` (here: `ℓ = 10⁴` suffices, `ℓ = 9999` does not). -/
theorem one_percent : relVar 10000 ≤ (1 / 100) ^ 2 ∧ (1 / 100 : ℝ) ^ 2 < relVar 9999 := by
  unfold relVar; constructor <;> norm_num

/-- Total number of `a_ℓm` up to `L`: `Σ_{ℓ=0}^{L} (2ℓ+1) = (L+1)²`. -/
theorem modes_up_to (L : ℕ) : ∑ l ∈ Finset.range (L + 1), (2 * l + 1) = (L + 1) ^ 2 := by
  induction L with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

/-- Partial-sky inflation of the variance: `f_sky = 0.8` multiplies it by `1.25`. -/
theorem fsky_factor : (1 : ℝ) / 0.8 = 1.25 := by norm_num

end WikiPhysics.CosmicVariance
