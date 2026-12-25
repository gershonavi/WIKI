import WikiPhysics.Basic

/-!
# Moshinsky atom (אטום מושינסקי)

**No experimental axiom.** The Moshinsky atom is an exactly solvable model (two particles
in a harmonic trap with a harmonic interaction `½K r₁₂²`). The file checks:
* separation (per Cartesian component, `m = 1`): with `X = (x₁ + x₂)/2`, `x = x₁ − x₂`,
  `½ω²(x₁² + x₂²) + ½K(x₁ − x₂)² = ω²X² + ¼(ω² + 2K)x²`, so the relative frequency is
  `√(ω² + 2K)`;
* Hartree–Fock: `E(α) = 3α/2 + 3(ω² + K)/(2α)` has `E′(α) = 0` at `α = √(ω² + K)`, with
  `E_HF = 3√(ω² + K)`;
* the correlation energy is never positive: `(√a + √c)/2 ≤ √((a + c)/2)`, i.e.
  `(3/2)(ω + √(ω² + 2K)) ≤ 3√(ω² + K)`.
-/

namespace WikiPhysics.MoshinskyAtom

open Real

theorem separation (ω K x1 x2 : ℝ) :
    1 / 2 * ω ^ 2 * (x1 ^ 2 + x2 ^ 2) + 1 / 2 * K * (x1 - x2) ^ 2
      = ω ^ 2 * ((x1 + x2) / 2) ^ 2 + 1 / 4 * (ω ^ 2 + 2 * K) * (x1 - x2) ^ 2 := by
  ring

/-- Stationarity of the Hartree–Fock energy: `3/2 − 3s²/(2s²) = 0`. -/
theorem hf_stationary (s : ℝ) (hs : 0 < s) : 3 / 2 - 3 * s ^ 2 / (2 * s ^ 2) = 0 := by
  have h : s ^ 2 ≠ 0 := by positivity
  have e : 3 * s ^ 2 / (2 * s ^ 2) = 3 / 2 := by
    rw [div_eq_iff (mul_ne_zero two_ne_zero h)]; ring
  rw [e]; ring

theorem hf_energy (s : ℝ) (hs : 0 < s) : 3 * s / 2 + 3 * s ^ 2 / (2 * s) = 3 * s := by
  have h : s ≠ 0 := hs.ne'
  have e : 3 * s ^ 2 / (2 * s) = 3 * s / 2 := by
    rw [div_eq_iff (mul_ne_zero two_ne_zero h)]; ring
  rw [e]; ring

/-- Concavity of the square root (the key step for `E_c ≤ 0`). -/
theorem sqrt_concave (a c : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    Real.sqrt a + Real.sqrt c ≤ 2 * Real.sqrt ((a + c) / 2) := by
  have h1 := Real.sq_sqrt ha
  have h2 := Real.sq_sqrt hc
  have h3 := Real.sq_sqrt (show (0:ℝ) ≤ (a + c) / 2 by linarith)
  have hsa := Real.sqrt_nonneg a
  have hsc := Real.sqrt_nonneg c
  have hr : 0 ≤ 2 * Real.sqrt ((a + c) / 2) := by positivity
  have key : (Real.sqrt a + Real.sqrt c) ^ 2 ≤ (2 * Real.sqrt ((a + c) / 2)) ^ 2 := by
    nlinarith [sq_nonneg (Real.sqrt a - Real.sqrt c)]
  calc Real.sqrt a + Real.sqrt c = Real.sqrt ((Real.sqrt a + Real.sqrt c) ^ 2) :=
        (Real.sqrt_sq (by positivity)).symm
    _ ≤ Real.sqrt ((2 * Real.sqrt ((a + c) / 2)) ^ 2) := Real.sqrt_le_sqrt key
    _ = 2 * Real.sqrt ((a + c) / 2) := Real.sqrt_sq hr

theorem correlation_nonpositive (ω K : ℝ) (hω : 0 < ω) (hK : 0 ≤ ω ^ 2 + 2 * K) :
    3 / 2 * (ω + Real.sqrt (ω ^ 2 + 2 * K)) ≤ 3 * Real.sqrt (ω ^ 2 + K) := by
  have h := sqrt_concave (ω ^ 2) (ω ^ 2 + 2 * K) (by positivity) hK
  rw [Real.sqrt_sq hω.le] at h
  have e : (ω ^ 2 + (ω ^ 2 + 2 * K)) / 2 = ω ^ 2 + K := by ring
  rw [e] at h
  linarith

end WikiPhysics.MoshinskyAtom
