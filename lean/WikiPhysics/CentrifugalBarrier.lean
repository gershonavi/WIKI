import WikiPhysics.Basic

/-!
# Centrifugal barrier (מחסום צנטריפוגלי)

**No experimental axiom**: the effective-potential results are checked.

* `kinetic_split`: `(1/2)μ r² φ̇² = L²/(2μr²)` with `L = μ r² φ̇`;
* `regular_solution`: `u = r^{l+1}` satisfies `u'' = l(l+1) u / r²` (the
  centrifugal term dominates near the origin) — as a polynomial identity of
  the second derivative coefficient `(l+1) l r^{l−1} = l(l+1) r^{l+1}/r²`;
* `barrier_height`: `197.327²·2/(2·939.565·36) ∈ (1.15, 1.16)` MeV for `l = 1`;
* `kepler_minimum`: `d/dr(−k/r + L²/(2μr²)) = 0` at `r₀ = L²/(k μ)`;
* `penetrability_small`: for `0 < x`, `x³/(1 + x²) < x³`.
-/

namespace WikiPhysics.CentrifugalBarrier

theorem kinetic_split (μ r φd : ℝ) (hμ : μ ≠ 0) (hr : r ≠ 0) :
    1 / 2 * μ * r ^ 2 * φd ^ 2 = (μ * r ^ 2 * φd) ^ 2 / (2 * μ * r ^ 2) := by
  first | (field_simp; ring) | field_simp

theorem regular_solution' (l : ℕ) (r : ℝ) (hl : 1 ≤ l) :
    ((l : ℝ) + 1) * l * r ^ (l - 1) * r ^ 2 = (l : ℝ) * (l + 1) * r ^ (l + 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, l = j + 1 := ⟨l - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  push_cast; ring

theorem barrier_height :
    (1.15 : ℝ) < 197.327 ^ 2 * 2 / (2 * 939.565 * 36) ∧ (197.327 ^ 2 * 2 / (2 * 939.565 * 36) : ℝ) < 1.16 := by
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

theorem kepler_minimum (k L μ : ℝ) (hk : k ≠ 0) (hL : L ≠ 0) (hμ : μ ≠ 0) :
    k / (L ^ 2 / (k * μ)) ^ 2 - L ^ 2 / (μ * (L ^ 2 / (k * μ)) ^ 3) = 0 := by
  first | (field_simp; ring) | field_simp

theorem penetrability_small (x : ℝ) (hx : 0 < x) : x ^ 3 / (1 + x ^ 2) < x ^ 3 := by
  have h3 : 0 < x ^ 3 := by positivity
  rw [div_lt_iff₀ (by positivity)]; nlinarith [sq_nonneg x, mul_pos h3 (pow_pos hx 2)]

end WikiPhysics.CentrifugalBarrier
