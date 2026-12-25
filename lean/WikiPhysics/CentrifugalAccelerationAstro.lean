import WikiPhysics.Basic

/-!
# Centrifugal acceleration (astrophysics) (תאוצה צנטריפוגלית (אסטרופיזיקה))

**No experimental axiom.** The mechanism is a theoretical model; the pulsar periods used for
the light-cylinder radii are quoted inputs (Crab `P = 33.7 ms`, a 1 ms pulsar), not tested
predictions. Exact checks:
* Jacobi integral of a bead on a wire rotating with `Ω` (`L = −mc²/γ`): with
  `1/γ² = 1 − (ṙ² + Ω²r²)/c²`, the energy in the rotating frame
  `γ m ṙ² + m c²/γ` equals `γ m c² (1 − Ω²r²/c²)`;
* hence `γ(1 − r²/r_L²) = γ₀(1 − r₀²/r_L²)` with `r_L = c/Ω`, and `γ` grows without bound as
  `r → r_L` (shown: `γ > K` once `1 − x² < γ₀(1 − x₀²)/K`);
* Newtonian limit: `r = r₀ cosh(Ω t)` solves `r̈ = Ω² r` (two `HasDerivAt` steps);
* light-cylinder radii `cP/2π`: Crab between 1.607e6 and 1.609e6 m; 1 ms pulsar between
  47.7 and 47.72 km.
-/

namespace WikiPhysics.CentrifugalAccelerationAstro

open WikiPhysics Real

theorem jacobi_integral (γ m c rd Ω r : ℝ) (hγ : γ ≠ 0) (hc : c ≠ 0)
    (h : 1 / γ ^ 2 = 1 - (rd ^ 2 + Ω ^ 2 * r ^ 2) / c ^ 2) :
    γ * m * rd ^ 2 + m * c ^ 2 / γ = γ * m * c ^ 2 * (1 - Ω ^ 2 * r ^ 2 / c ^ 2) := by
  have h2 : m * c ^ 2 / γ = γ * m * c ^ 2 * (1 / γ ^ 2) := by field_simp
  rw [h2, h]
  field_simp
  ring

theorem gamma_unbounded (γ0 x0 x K : ℝ) (hK : 0 < K) (hx : 0 < 1 - x ^ 2) (hA : 0 < γ0 * (1 - x0 ^ 2))
    (hclose : 1 - x ^ 2 < γ0 * (1 - x0 ^ 2) / K) :
    K < γ0 * (1 - x0 ^ 2) / (1 - x ^ 2) := by
  rw [lt_div_iff₀ hx]
  rw [lt_div_iff₀ hK] at hclose
  linarith

theorem newtonian (r0 Ω t : ℝ) :
    HasDerivAt (fun s => r0 * Ω * Real.sinh (Ω * s)) (Ω ^ 2 * (r0 * Real.cosh (Ω * t))) t ∧
    HasDerivAt (fun s => r0 * Real.cosh (Ω * s)) (r0 * Ω * Real.sinh (Ω * t)) t := by
  have h1 : HasDerivAt (fun s => Ω * s) Ω t := by simpa using (hasDerivAt_id t).const_mul Ω
  constructor
  · have h := (h1.sinh).const_mul (r0 * Ω)
    convert h using 1; ring
  · have h := (h1.cosh).const_mul r0
    convert h using 1; ring

theorem crab_light_cylinder : (1.607e6:ℝ) < c * 0.0337 / (2 * π) ∧ c * 0.0337 / (2 * π) < 1.609e6 := by
  have h1 := Real.pi_gt_d4; have h2 := Real.pi_lt_d4
  have hp : (0:ℝ) < 2 * π := by positivity
  unfold c
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

theorem ms_light_cylinder : (47.7e3:ℝ) < c * 0.001 / (2 * π) ∧ c * 0.001 / (2 * π) < 47.72e3 := by
  have h1 := Real.pi_gt_d4; have h2 := Real.pi_lt_d4
  have hp : (0:ℝ) < 2 * π := by positivity
  unfold c
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

end WikiPhysics.CentrifugalAccelerationAstro
