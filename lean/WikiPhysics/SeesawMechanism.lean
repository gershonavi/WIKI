import WikiPhysics.Basic

/-!
# Seesaw mechanism — מנגנון הנדנדה

**Experimental axiom.** `dm31`: Δm²₃₁ = (2.534 +0.025 −0.023)·10⁻³ eV² (NuFIT 6.0, normal ordering, without the
Super-Kamiokande atmospheric table; published 1σ range). We use exactly the interval [2.511, 2.559]·10⁻³.

From it, for every value in the bar:
* `heaviest_mass`: any `m₃ ≥ 0` with `m₃² = m₁² + Δm²₃₁` satisfies `m₃ > 0.050` eV;
* `zero_mass_excluded`: `m₁ = m₃` is excluded;
* `heavy_scale`: with `D = 174 GeV` and `m₃` minimal (`m₁ = 0`), `M = D²/m₃` lies between 5.9·10¹⁴ and
  6.1·10¹⁴ GeV. This is an illustration: D is an assumption, not a measurement.

Exact algebra: `eigen_sum`, `eigen_product`, `eigen_root`, `integer_example` (matrix `!![0,3;3,8]`),
`light_upper` (the light mass never exceeds D²/M), `integrate_out`, `two_flavour`
(the rank-one 2×2 example) and `rank_one_det`. The remaining theorems are the worked numbers.

**Not checked:** that neutrinos are Majorana particles, the leptogenesis bound and the Higgs-mass estimate as physics
(only their arithmetic).
-/

namespace WikiPhysics.SeesawMechanism

open Real

noncomputable section

axiom dm31 : ℝ
axiom dm31_bar : (⟨2.511e-3, 2.559e-3⟩ : Bar).mem dm31

theorem heaviest_mass (m1 m3 : ℝ) (h3 : 0 ≤ m3) (h : m3 ^ 2 = m1 ^ 2 + dm31) : 0.05 < m3 := by
  obtain ⟨a, b⟩ := dm31_bar
  by_contra hc
  push_neg at hc
  have : m3 ^ 2 ≤ 0.05 ^ 2 := pow_le_pow_left₀ h3 hc 2
  norm_num at this a
  nlinarith [sq_nonneg m1]

theorem zero_mass_excluded (m1 m3 : ℝ) (h : m3 ^ 2 = m1 ^ 2 + dm31) : m3 ≠ m1 := by
  obtain ⟨a, b⟩ := dm31_bar
  intro e
  rw [e] at h
  norm_num at a
  linarith

/-- M in GeV; m3 in eV; D = 174 GeV = 1.74e11 eV. -/
theorem heavy_scale (m3 : ℝ) (h3 : 0 ≤ m3) (h : m3 ^ 2 = dm31) :
    5.9e14 < (1.74e11) ^ 2 / m3 / 1e9 ∧ (1.74e11) ^ 2 / m3 / 1e9 < 6.1e14 := by
  obtain ⟨a, b⟩ := dm31_bar
  norm_num at a b
  have lo : 0.0501 < m3 := by
    by_contra hc
    push_neg at hc
    have : m3 ^ 2 ≤ 0.0501 ^ 2 := pow_le_pow_left₀ h3 hc 2
    norm_num at this
    linarith
  have up : m3 < 0.0506 := by
    by_contra hc
    push_neg at hc
    have : (0.0506 : ℝ) ^ 2 ≤ m3 ^ 2 := pow_le_pow_left₀ (by norm_num) hc 2
    norm_num at this
    linarith
  have hp : 0 < m3 := by linarith
  constructor
  · rw [lt_div_iff₀ (by norm_num), lt_div_iff₀ hp]; norm_num; linarith
  · rw [div_lt_iff₀ (by norm_num), div_lt_iff₀ hp]; norm_num; linarith

/-! ## Two-by-two diagonalisation -/

def lp (D M : ℝ) : ℝ := (M + Real.sqrt (M ^ 2 + 4 * D ^ 2)) / 2
def lm (D M : ℝ) : ℝ := (M - Real.sqrt (M ^ 2 + 4 * D ^ 2)) / 2

theorem eigen_sum (D M : ℝ) : lp D M + lm D M = M := by unfold lp lm; ring

theorem eigen_product (D M : ℝ) : lp D M * lm D M = -D ^ 2 := by
  have q := Real.sq_sqrt (show (0 : ℝ) ≤ M ^ 2 + 4 * D ^ 2 by positivity)
  unfold lp lm
  linear_combination (-(1 / 4)) * q

theorem eigen_root (D M : ℝ) : lm D M ^ 2 - M * lm D M - D ^ 2 = 0 := by
  have s := eigen_sum D M
  have p := eigen_product D M
  have e : lp D M = M - lm D M := by linarith
  rw [e] at p
  linear_combination -p

/-- For M > 0 the light mass `−λ₋` is below `D²/M`. -/
theorem light_upper (D M : ℝ) (hM : 0 < M) : -lm D M ≤ D ^ 2 / M := by
  have h : Real.sqrt (M ^ 2 + 4 * D ^ 2) ≤ M + 2 * D ^ 2 / M := by
    have hx : 0 ≤ M + 2 * D ^ 2 / M := by positivity
    rw [Real.sqrt_le_left hx]
    have e : (M + 2 * D ^ 2 / M) ^ 2 = M ^ 2 + 4 * D ^ 2 * (M / M) + (2 * D ^ 2 / M) ^ 2 := by ring
    rw [e, div_self hM.ne']
    nlinarith [sq_nonneg (2 * D ^ 2 / M)]
  have e2 : 2 * D ^ 2 / M = 2 * (D ^ 2 / M) := by ring
  rw [e2] at h
  unfold lm
  linarith

theorem integer_example :
    (!![(0 : ℝ), 3; 3, 8]).mulVec ![3, -1] = (-1 : ℝ) • ![(3 : ℝ), -1] ∧
    (!![(0 : ℝ), 3; 3, 8]).mulVec ![1, 3] = (9 : ℝ) • ![(1 : ℝ), 3] := by
  constructor <;> (ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num)

/-- Eliminating the heavy field: at `N = −Dν/M`, `DνN + ½MN² = −½(D²/M)ν²`. -/
theorem integrate_out (D M ν : ℝ) (hM : M ≠ 0) :
    D * ν * (-(D * ν / M)) + 1 / 2 * M * (-(D * ν / M)) ^ 2 = -(1 / 2) * (D ^ 2 / M) * ν ^ 2 := by
  have e : 1 / 2 * M * (-(D * ν / M)) ^ 2 = 1 / 2 * (D * ν) ^ 2 / M * (M / M) := by ring
  rw [e, div_self hM]; ring

theorem two_flavour : (9 : ℝ) * 16 - 12 * 12 = 0 ∧ ((9 : ℝ) + 16) / 100 = 0.25 ∧
    (9 : ℝ) * 3 + 12 * 4 = 25 * 3 ∧ (12 : ℝ) * 3 + 16 * 4 = 25 * 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

theorem rank_one_det (a b : ℝ) : a * a * (b * b) - a * b * (a * b) = 0 := by ring

/-! ## Numbers -/

theorem yukawa : 2.8e-13 < 1.41421 * 0.05 / (2.46e11 : ℝ) ∧ 1.41421 * 0.05 / (2.46e11 : ℝ) < 2.9e-13 := by
  constructor <;> norm_num

theorem table_values :
    5.2e12 < (0.511e6 : ℝ) ^ 2 / 0.05 ∧ (0.511e6 : ℝ) ^ 2 / 0.05 < 5.3e12 ∧
    2.2e17 < (105.7e6 : ℝ) ^ 2 / 0.05 ∧ (105.7e6 : ℝ) ^ 2 / 0.05 < 2.3e17 ∧
    6.3e19 < (1.777e9 : ℝ) ^ 2 / 0.05 ∧ (1.777e9 : ℝ) ^ 2 / 0.05 < 6.4e19 ∧
    6.0e23 < (1.74e11 : ℝ) ^ 2 / 0.05 ∧ (1.74e11 : ℝ) ^ 2 / 0.05 < 6.1e23 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

theorem inverse_seesaw : (500 : ℝ) * (10 / 1000) ^ 2 = 0.05 := by norm_num

theorem leptogenesis_number :
    9.8e-8 < 3 / (8 * π) * (1e9 * 5e-11) / 246 ^ 2 ∧ 3 / (8 * π) * (1e9 * 5e-11) / 246 ^ 2 < 9.9e-8 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have hp : (0 : ℝ) < 8 * π := by positivity
  have e : 3 / (8 * π) * (1e9 * 5e-11) / 246 ^ 2 = 3 * (1e9 * 5e-11) / 246 ^ 2 / (8 * π) := by ring
  rw [e]
  constructor
  · rw [lt_div_iff₀ hp]; norm_num; linarith
  · rw [div_lt_iff₀ hp]; norm_num; linarith

theorem higgs_shift :
    (204 : ℝ) ^ 2 < 5e-11 * (1e7) ^ 3 / (2 * π ^ 2 * 246 ^ 2) ∧
    5e-11 * (1e7) ^ 3 / (2 * π ^ 2 * 246 ^ 2) < (205 : ℝ) ^ 2 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have a : (9.869 : ℝ) < π ^ 2 := by nlinarith
  have b : π ^ 2 < (9.8697 : ℝ) := by nlinarith
  have hp : (0 : ℝ) < 2 * π ^ 2 * 246 ^ 2 := by positivity
  constructor
  · rw [lt_div_iff₀ hp]; norm_num; linarith
  · rw [div_lt_iff₀ hp]; norm_num; linarith

end

end WikiPhysics.SeesawMechanism
