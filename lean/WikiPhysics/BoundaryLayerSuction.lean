import WikiPhysics.Basic

/-!
# Boundary layer suction (יניקת שכבת הגבול)

**No experimental axiom**: the critical Reynolds number of the asymptotic
suction profile (about 54 000) is a linear-stability result, and the flight
programmes (X-21, 757, A320 fin, 787-9) report laminar extent, not a single number
that this theory predicts with an error bar. The checks are of the exact
Navier–Stokes solution and of the worked numbers.

Checks:
* `profile_solves`: `u(y) = U(1 − e^{−a y})` with `a = v_w/ν` satisfies
  `−v_w u' = ν u''` (derivatives computed with `HasDerivAt`), and `u(0) = 0`;
* thicknesses: `δ* = 1/a`, `θ = 1/a − 1/(2a) = 1/(2a)`, `H = δ*/θ = 2`;
* friction: `μ U a = ρ U v_w` with `μ = ρν`, so `c_f = 2 v_w / U`;
* cruise example: `δ* = 3.5e-5/0.2 = 1.75e-4 m`, `Re_δ* = U/v_w = 1000`;
* stability: `200/54000 < 0.0038` m/s (minimum suction speed at 200 m/s) and
  the Blasius onset `(520/1.7208)²` between 9.1e4 and 9.2e4.
-/

namespace WikiPhysics.BoundaryLayerSuction

open WikiPhysics

theorem profile_solves (U a ν y : ℝ) :
    HasDerivAt (fun y => U * (1 - Real.exp (-(a * y)))) (U * a * Real.exp (-(a * y))) y ∧
    HasDerivAt (fun y => U * a * Real.exp (-(a * y))) (-(U * a ^ 2) * Real.exp (-(a * y))) y ∧
    (-(a * ν)) * (U * a * Real.exp (-(a * y))) = ν * (-(U * a ^ 2) * Real.exp (-(a * y))) := by
  have hl : HasDerivAt (fun y => -(a * y)) (-a) y := by
    simpa using ((hasDerivAt_id y).const_mul a).neg
  have he : HasDerivAt (fun y => Real.exp (-(a * y))) (Real.exp (-(a * y)) * (-a)) y := hl.exp
  refine ⟨?_, ?_, by ring⟩
  · have := (he.const_sub 1).const_mul U
    convert this using 1; ring
  · have := he.const_mul (U * a)
    convert this using 1; ring

theorem profile_wall (U a : ℝ) : U * (1 - Real.exp (-(a * 0))) = 0 := by simp

theorem thicknesses (a : ℝ) (ha : a ≠ 0) :
    1 / a - 1 / (2 * a) = 1 / (2 * a) ∧ (1 / a) / (1 / (2 * a)) = 2 := by
  constructor
  · field_simp; ring
  · field_simp

theorem friction (ρ ν U v : ℝ) (hν : ν ≠ 0) (hU : U ≠ 0) (hρ : ρ ≠ 0) :
    (ρ * ν) * U * (v / ν) = ρ * U * v ∧ (ρ * U * v) / (1 / 2 * ρ * U ^ 2) = 2 * v / U := by
  constructor
  · field_simp
  · field_simp; ring

theorem cruise : (3.5e-5:ℝ) / 0.2 = 1.75e-4 ∧ (200:ℝ) / 0.2 = 1000 := by norm_num

theorem stability : (200:ℝ) / 54000 < 0.0038 ∧
    (9.1e4:ℝ) < (520 / 1.7208) ^ 2 ∧ (520 / 1.7208:ℝ) ^ 2 < 9.2e4 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

end WikiPhysics.BoundaryLayerSuction
