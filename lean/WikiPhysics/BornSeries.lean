import WikiPhysics.Basic

/-!
# Born series (טור בורן)

**No experimental axiom**: the Born series is a mathematical expansion; the
article's numbers (Rutherford cross section, delta-well reflection) are
evaluations, not comparisons with a measurement.

Exact checks for the solvable delta well `V = −α δ(x)`, where every term of
the series is a power of `z = iβ`, `β = mα/(ħ²k)`:
* the Born series `Σ_{n≥1} zⁿ` sums to `z/(1−z)` when `‖z‖ < 1`;
* the reflection and transmission probabilities are `β²/(1+β²)` and
  `1/(1+β²)`, and they add to 1;
* the convergence boundary `β = 1` is exactly the bound-state energy:
  `ħ²k²/2m = mα²/2ħ²` ⇔ `mα/(ħ²k) = 1`;
* the terms do not tend to zero when `β ≥ 1`;
* the resolvent identity `G = G₀ + G₀ V G` for scalars.
-/

namespace WikiPhysics.BornSeries

open Complex

/-- Geometric Born series for the delta well. -/
theorem born_sum (z : ℂ) (hz : ‖z‖ < 1) : HasSum (fun n : ℕ => z ^ (n + 1)) (z / (1 - z)) := by
  have h := hasSum_geometric_of_norm_lt_one hz
  have h2 := h.mul_left z
  have : (fun n : ℕ => z * z ^ n) = fun n => z ^ (n + 1) := by funext n; ring
  rw [this] at h2
  convert h2 using 1
  field_simp

/-- Reflection probability `|iβ/(1 − iβ)|² = β²/(1+β²)`. -/
theorem reflection (β : ℝ) :
    Complex.normSq (I * β / (1 - I * β)) = β ^ 2 / (1 + β ^ 2) := by
  rw [Complex.normSq_div]
  simp [Complex.normSq_apply]
  ring

/-- Transmission probability `|1/(1 − iβ)|² = 1/(1+β²)`. -/
theorem transmission (β : ℝ) : Complex.normSq (1 / (1 - I * β)) = 1 / (1 + β ^ 2) := by
  rw [Complex.normSq_div]
  simp [Complex.normSq_apply]
  ring

theorem unitarity (β : ℝ) : β ^ 2 / (1 + β ^ 2) + 1 / (1 + β ^ 2) = 1 := by
  have : 0 < 1 + β ^ 2 := by positivity
  field_simp; ring

/-- Convergence boundary = bound state: `ħ²k²/2m = mα²/2ħ²` iff `β = 1` (all positive). -/
theorem boundary_is_bound_state (m α hb k : ℝ) (hm : 0 < m) (ha : 0 < α) (hh : 0 < hb) (hk : 0 < k) :
    hb ^ 2 * k ^ 2 / (2 * m) = m * α ^ 2 / (2 * hb ^ 2) ↔ m * α / (hb ^ 2 * k) = 1 := by
  rw [div_eq_div_iff (by positivity) (by positivity), div_eq_one_iff_eq (by positivity)]
  constructor
  · intro h
    have h1 : (hb ^ 2 * k - m * α) * (hb ^ 2 * k + m * α) = 0 := by nlinarith
    rcases mul_eq_zero.mp h1 with h2 | h2
    · linarith
    · have : 0 < hb ^ 2 * k + m * α := by positivity
      linarith
  · intro h
    have e1 : m * α ^ 2 * (2 * m) = 2 * (m * α) ^ 2 := by ring
    have e2 : hb ^ 2 * k ^ 2 * (2 * hb ^ 2) = 2 * (hb ^ 2 * k) ^ 2 := by ring
    rw [e1, e2, h]

/-- For `β ≥ 1` the terms `|z|ⁿ = βⁿ` do not go to zero. -/
theorem terms_large (β : ℝ) (hb : 1 ≤ β) (n : ℕ) : 1 ≤ β ^ n := one_le_pow₀ hb

/-- Resolvent identity (scalar form): `G = G₀ + G₀ V G` with `G = 1/(G₀⁻¹ − V)`. -/
theorem resolvent (G0 V : ℝ) (h0 : G0 ≠ 0) (h : 1 / G0 - V ≠ 0) :
    1 / (1 / G0 - V) = G0 + G0 * V * (1 / (1 / G0 - V)) := by
  field_simp
  have : 1 - G0 * V ≠ 0 := by
    intro h1; apply h; field_simp; linarith
  field_simp
  ring

end WikiPhysics.BornSeries
