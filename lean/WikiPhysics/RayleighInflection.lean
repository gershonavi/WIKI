import Mathlib

/-!
# Rayleigh's inflection-point theorem

From Rayleigh's equation one obtains `c_i ∫ U'' |φ|² / |U - c|² dy = 0`. Checked here:
(1) a discretised version of the key step — if U'' < 0 at every node and the weights
are positive, the weighted sum is negative, so `c_i` must vanish; (2) plane Poiseuille
`U = 1 - y²` has `U'' = -2` (no inflection point); (3) the tanh mixing layer satisfies
Fjørtoft's condition `U''(U - U_s) = -2 tanh² sech² ≤ 0`. No experimental axiom.
-/

namespace WikiPhysics.RayleighInflection

open Finset

/-- Weighted sum of strictly negative curvatures is negative. -/
theorem weighted_neg (n : ℕ) (Upp w : ℕ → ℝ) (hU : ∀ k, Upp k < 0) (hw : ∀ k, 0 < w k) :
    ∑ k ∈ range (n + 1), Upp k * w k < 0 := by
  have h : 0 < ∑ k ∈ range (n + 1), (-(Upp k) * w k) :=
    sum_pos (fun k _ => mul_pos (by linarith [hU k]) (hw k)) (by simp)
  have e : ∑ k ∈ range (n + 1), (-(Upp k) * w k) = -∑ k ∈ range (n + 1), Upp k * w k := by
    rw [← sum_neg_distrib]; apply sum_congr rfl; intro k _; ring
  linarith

/-- Hence `c_i · S = 0` with `S < 0` forces `c_i = 0` (no growing mode). -/
theorem ci_zero (ci S : ℝ) (hS : S < 0) (h : ci * S = 0) : ci = 0 := by
  rcases mul_eq_zero.mp h with h1 | h1
  · exact h1
  · linarith

/-- Plane Poiseuille `U = 1 - y²`: `U' = -2y`, `U'' = -2` everywhere. -/
theorem poiseuille_curvature (y : ℝ) :
    HasDerivAt (fun y => 1 - y ^ 2) (-(2 * y)) y ∧ HasDerivAt (fun y => -(2 * y)) (-2) y := by
  constructor
  · simpa using ((hasDerivAt_id y).pow 2).const_sub 1
  · simpa using ((hasDerivAt_id y).const_mul 2).neg

/-- Fjørtoft for the tanh layer (U_s = 0): `(-2 t s) · t ≤ 0` with `s = sech² ≥ 0`. -/
theorem fjortoft_tanh (t s : ℝ) (hs : 0 ≤ s) : (-2 * t * s) * (t - 0) ≤ 0 := by
  nlinarith [sq_nonneg t, mul_nonneg (sq_nonneg t) hs]

end WikiPhysics.RayleighInflection
