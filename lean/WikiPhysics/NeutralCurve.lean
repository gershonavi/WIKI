import Mathlib

/-!
# Neutral curve — Rayleigh–Bénard convection with free–free boundaries

Neutral curve `Ra(k) = (k² + π²)³ / k²`. With `q = k²`, `a = π²`:
`(q + a)³ - (27/4) a² q = (q - a/2)² (q + 4a) ≥ 0`, so the minimum is
`Ra_c = 27 π⁴ / 4 ≈ 657.5` at `k_c² = π²/2`. No experimental axiom.
-/

namespace WikiPhysics.NeutralCurve

open Real

theorem factorization (q a : ℝ) : (q + a) ^ 3 - 27 / 4 * a ^ 2 * q = (q - a / 2) ^ 2 * (q + 4 * a) := by ring

/-- `Ra(q) ≥ 27 a² / 4` for every `q > 0` (a ≥ 0). -/
theorem neutral_min (q a : ℝ) (hq : 0 < q) (ha : 0 ≤ a) : 27 / 4 * a ^ 2 ≤ (q + a) ^ 3 / q := by
  rw [le_div_iff₀ hq]
  have h := factorization q a
  have hnn : 0 ≤ (q - a / 2) ^ 2 * (q + 4 * a) := by
    apply mul_nonneg (sq_nonneg _); linarith
  linarith

/-- Equality at `q = a/2`. -/
theorem neutral_at_min (a : ℝ) (ha : 0 < a) : (a / 2 + a) ^ 3 / (a / 2) = 27 / 4 * a ^ 2 := by
  first | (field_simp; ring) | field_simp

/-- `Ra_c = 27 π⁴ / 4 ∈ (657.5, 657.6)`. -/
theorem Ra_c : (657.5:ℝ) < 27 / 4 * (π ^ 2) ^ 2 ∧ 27 / 4 * (π ^ 2) ^ 2 < 657.6 := by
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  have h1 : (3.141592:ℝ) ^ 4 < π ^ 4 := pow_lt_pow_left₀ p1 (by norm_num) (by norm_num)
  have h2 : π ^ 4 < (3.141593:ℝ) ^ 4 := pow_lt_pow_left₀ p2 Real.pi_pos.le (by norm_num)
  have e : (π ^ 2) ^ 2 = π ^ 4 := by ring
  rw [e]
  constructor
  · norm_num at h1; linarith
  · norm_num at h2; linarith

/-- Critical wavenumber `k_c = π/√2 ∈ (2.221, 2.222)`. -/
theorem k_c : (2.221:ℝ) < π / Real.sqrt 2 ∧ π / Real.sqrt 2 < 2.222 := by
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  have s1 : (1.41421:ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have s2 : Real.sqrt 2 < 1.41422 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs : 0 < Real.sqrt 2 := by linarith
  constructor
  · rw [lt_div_iff₀ hs]; nlinarith
  · rw [div_lt_iff₀ hs]; nlinarith

end WikiPhysics.NeutralCurve
