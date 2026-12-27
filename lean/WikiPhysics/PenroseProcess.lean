import WikiPhysics.Basic

/-!
# Penrose process — תהליך פנרוז

Geometric units G = c = 1, Kerr black hole of mass M and spin parameter a = J/M.

**No experimental axiom**: the Penrose process has not been observed directly; the article
discusses only theoretical limits. This file checks the algebra and the worked numbers:

* `horizon_root`: `r₊ = M + √(M² − a²)` solves `r² − 2Mr + a² = 0` (for a² ≤ M²).
* `mass_formula`: with `M_irr² = M r₊ / 2` and `J = aM`, `M_irr² + J²/(4 M_irr²) = M²`
  (Christodoulou's mass formula), for M, r₊ > 0.
* `extremal_irreducible`: for a = M, `r₊ = M` and `M_irr² = M²/2`;
  `extractable_extremal`: `1 − 1/√2 ∈ (0.2928, 0.2929)`.
* `single_split_extremal`: the single-splitting efficiency bound `(√2 − 1)/2 ∈ (0.2071, 0.2072)`.
* `spin09_horizon`, `spin09_extractable`: for a = 0.9 M, `r₊/M ∈ (1.4358, 1.4359)` and the
  extractable fraction `1 − √(r₊/2M) ∈ (0.152, 0.153)`.
* `ergo_equatorial`: on the equator `g_tt = −(1 − 2M/r)` vanishes at r = 2M and is positive at
  r = 1.5 M (inside the ergosphere), equal to 1/3.
* `split_example`: E₀ = 1 splitting into E₂ = −0.2 gives E₁ = 1.2, a 20% gain.
* `energy_10_suns`: `(1 − 1/√2)·10 M_☉ c²` is between 5.23·10⁴⁷ and 5.24·10⁴⁷ J.
-/

namespace WikiPhysics.PenroseProcess

noncomputable section

theorem horizon_root (M a : ℝ) (h : a ^ 2 ≤ M ^ 2) :
    (M + Real.sqrt (M ^ 2 - a ^ 2)) ^ 2 - 2 * M * (M + Real.sqrt (M ^ 2 - a ^ 2)) + a ^ 2 = 0 := by
  have hs : Real.sqrt (M ^ 2 - a ^ 2) ^ 2 = M ^ 2 - a ^ 2 := Real.sq_sqrt (by linarith)
  nlinarith [hs]

theorem mass_formula (M a r : ℝ) (hM : 0 < M) (hr : 0 < r) (hroot : r ^ 2 - 2 * M * r + a ^ 2 = 0) :
    M * r / 2 + (a * M) ^ 2 / (4 * (M * r / 2)) = M ^ 2 := by
  have ha : a ^ 2 = 2 * M * r - r ^ 2 := by linarith
  have e : (a * M) ^ 2 = (2 * M * r - r ^ 2) * M ^ 2 := by rw [mul_pow, ha]
  rw [e]
  have hMr : M * r ≠ 0 := by positivity
  field_simp
  ring

theorem extremal_irreducible (M : ℝ) (hM : 0 ≤ M) :
    M + Real.sqrt (M ^ 2 - M ^ 2) = M ∧ M * M / 2 = M ^ 2 / 2 := by
  constructor
  · simp
  · ring

theorem extractable_extremal :
    (0.2928 : ℝ) < 1 - 1 / Real.sqrt 2 ∧ 1 - 1 / Real.sqrt 2 < 0.2929 := by
  have h1 : (1.4142 : ℝ) < Real.sqrt 2 := by
    rw [show (1.4142 : ℝ) = Real.sqrt (1.4142 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h2 : Real.sqrt 2 < 1.41422 := by
    rw [show (1.41422 : ℝ) = Real.sqrt (1.41422 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hp : 0 < Real.sqrt 2 := by linarith
  constructor
  · have : 1 / Real.sqrt 2 < 0.7072 := by rw [div_lt_iff₀ hp]; nlinarith
    linarith
  · have : 0.7071 < 1 / Real.sqrt 2 := by rw [lt_div_iff₀ hp]; nlinarith
    linarith

theorem single_split_extremal :
    (0.2071 : ℝ) < (Real.sqrt 2 - 1) / 2 ∧ (Real.sqrt 2 - 1) / 2 < 0.2072 := by
  have h1 : (1.4142 : ℝ) < Real.sqrt 2 := by
    rw [show (1.4142 : ℝ) = Real.sqrt (1.4142 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h2 : Real.sqrt 2 < 1.4144 := by
    rw [show (1.4144 : ℝ) = Real.sqrt (1.4144 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  constructor <;> linarith

theorem spin09_horizon :
    (1.4358 : ℝ) < 1 + Real.sqrt (1 - 0.9 ^ 2) ∧ 1 + Real.sqrt (1 - 0.9 ^ 2) < 1.4359 := by
  have e : (1 : ℝ) - 0.9 ^ 2 = 0.19 := by norm_num
  rw [e]
  have h1 : (0.4358 : ℝ) < Real.sqrt 0.19 := by
    rw [show (0.4358 : ℝ) = Real.sqrt (0.4358 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h2 : Real.sqrt 0.19 < 0.4359 := by
    rw [show (0.4359 : ℝ) = Real.sqrt (0.4359 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  constructor <;> linarith

/-- for r₊ ∈ (1.4358, 1.4359), `1 − √(r₊/2) ∈ (0.152, 0.153)` -/
theorem spin09_extractable (r : ℝ) (h1 : 1.4358 < r) (h2 : r < 1.4359) :
    (0.152 : ℝ) < 1 - Real.sqrt (r / 2) ∧ 1 - Real.sqrt (r / 2) < 0.153 := by
  have l : Real.sqrt (r / 2) < 0.848 := by
    rw [show (0.848 : ℝ) = Real.sqrt (0.848 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by linarith) (by nlinarith)
  have u : 0.847 < Real.sqrt (r / 2) := by
    rw [show (0.847 : ℝ) = Real.sqrt (0.847 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by nlinarith)
  constructor <;> linarith

theorem ergo_equatorial : (1 : ℝ) - 2 * 1 / 2 = 0 ∧ -(1 - 2 * 1 / (1.5 : ℝ)) = 1 / 3 := by
  constructor <;> norm_num

theorem split_example : (1 : ℝ) - (-0.2) = 1.2 ∧ ((1.2 : ℝ) - 1) / 1 = 0.2 := by
  constructor <;> norm_num

theorem energy_10_suns :
    (5.23e47 : ℝ) < (1 - 1 / Real.sqrt 2) * (10 * 1.989e30) * 299792458 ^ 2 ∧
    (1 - 1 / Real.sqrt 2) * (10 * 1.989e30) * 299792458 ^ 2 < 5.24e47 := by
  have h := extractable_extremal
  constructor <;> nlinarith [h.1, h.2]

end

end WikiPhysics.PenroseProcess
