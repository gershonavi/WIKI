import WikiPhysics.Basic

/-!
# Beltrami flow — זרימת בלטרמי

* `lamb_vector_zero`: if ω = α u componentwise then u × ω = 0;
* `helix_curl`: for u = (sin kz, cos kz, 0): −∂_z u_y = k u_x and ∂_z u_x = k u_y;
* `abc_curl_x`, `abc_curl_y`, `abc_curl_z`: the three components of curl u = k u for the ABC flow, from the partial derivatives
  (each partial derivative is a `HasDerivAt` statement);
* `trkal_decay`: u₀ e^(−να²t) solves u' = −να² u; `energy_rate`: the square decays at twice the rate;
* `taylor_vorticity`: for ψ = cos kx cos ky the second derivatives give −∇²ψ = 2k²ψ;
* `helicity_bound`: the final step of the lower bound, from Cauchy–Schwarz and the spectral gap;
* `bernoulli_tube` is algebra: p(r) − p(0) = ½ρu₀²(1 − J0² − J1²);
* `water_example`: decay rate 0.394–0.395 per second for a 1 cm pattern in water.

**No experimental axiom**: the article compares no measured value with a prediction. **Not checked:** the vector identities on
ℝ³ as such, the Bessel-function relations, Arnold's theorem, chaos in the ABC flow (numerical figure), and Taylor relaxation.
-/

namespace WikiPhysics.BeltramiFlow

open Real

noncomputable section

theorem lamb_vector_zero (a u v w : ℝ) :
    v * (a * w) - w * (a * v) = 0 ∧ w * (a * u) - u * (a * w) = 0 ∧ u * (a * v) - v * (a * u) = 0 := by
  refine ⟨by ring, by ring, by ring⟩

theorem dsin (k z : ℝ) : HasDerivAt (fun s => Real.sin (k * s)) (k * Real.cos (k * z)) z := by
  have l : HasDerivAt (fun s : ℝ => k * s) k z := by simpa using (hasDerivAt_id z).const_mul k
  refine l.sin.congr_deriv ?_
  ring

theorem dcos (k z : ℝ) : HasDerivAt (fun s => Real.cos (k * s)) (-(k * Real.sin (k * z))) z := by
  have l : HasDerivAt (fun s : ℝ => k * s) k z := by simpa using (hasDerivAt_id z).const_mul k
  refine l.cos.congr_deriv ?_
  ring

theorem helix_curl (k z : ℝ) :
    HasDerivAt (fun s => -Real.cos (k * s)) (k * Real.sin (k * z)) z ∧
    HasDerivAt (fun s => Real.sin (k * s)) (k * Real.cos (k * z)) z := by
  refine ⟨?_, dsin k z⟩
  simpa using (dcos k z).neg

/-- ∂_y u_z − ∂_z u_y = k u_x, with u_z = C sin ky + B cos kx and u_y = B sin kx + A cos kz. -/
theorem abc_curl_x (A B C k x y z : ℝ) :
    ∃ p q : ℝ, HasDerivAt (fun s => C * Real.sin (k * s) + B * Real.cos (k * x)) p y ∧
      HasDerivAt (fun s => B * Real.sin (k * x) + A * Real.cos (k * s)) q z ∧
      p - q = k * (A * Real.sin (k * z) + C * Real.cos (k * y)) := by
  refine ⟨_, _, ((dsin k y).const_mul C).add_const _, ((dcos k z).const_mul A).const_add _, ?_⟩
  ring

/-- ∂_z u_x − ∂_x u_z = k u_y. -/
theorem abc_curl_y (A B C k x y z : ℝ) :
    ∃ p q : ℝ, HasDerivAt (fun s => A * Real.sin (k * s) + C * Real.cos (k * y)) p z ∧
      HasDerivAt (fun s => C * Real.sin (k * y) + B * Real.cos (k * s)) q x ∧
      p - q = k * (B * Real.sin (k * x) + A * Real.cos (k * z)) := by
  refine ⟨_, _, ((dsin k z).const_mul A).add_const _, ((dcos k x).const_mul B).const_add _, ?_⟩
  ring

/-- ∂_x u_y − ∂_y u_x = k u_z. -/
theorem abc_curl_z (A B C k x y z : ℝ) :
    ∃ p q : ℝ, HasDerivAt (fun s => B * Real.sin (k * s) + A * Real.cos (k * z)) p x ∧
      HasDerivAt (fun s => A * Real.sin (k * z) + C * Real.cos (k * s)) q y ∧
      p - q = k * (C * Real.sin (k * y) + B * Real.cos (k * x)) := by
  refine ⟨_, _, ((dsin k x).const_mul B).add_const _, ((dcos k y).const_mul C).const_add _, ?_⟩
  ring

theorem trkal_decay (u0 r t : ℝ) :
    HasDerivAt (fun s => u0 * Real.exp (-(r * s))) (-r * (u0 * Real.exp (-(r * t)))) t := by
  have l : HasDerivAt (fun s : ℝ => -(r * s)) (-r) t := by
    simpa using ((hasDerivAt_id t).const_mul r).neg
  refine (l.exp.const_mul u0).congr_deriv ?_
  ring

theorem energy_rate (u0 r t : ℝ) : (u0 * Real.exp (-(r * t))) ^ 2 = u0 ^ 2 * Real.exp (-(2 * r * t)) := by
  have e : -(2 * r * t) = -(r * t) + -(r * t) := by ring
  rw [e, Real.exp_add]; ring

theorem taylor_vorticity (k x y : ℝ) :
    HasDerivAt (fun s => -(k * Real.sin (k * s)) * Real.cos (k * y)) (-(k ^ 2) * (Real.cos (k * x) * Real.cos (k * y))) x ∧
    -(-(k ^ 2) * (Real.cos (k * x) * Real.cos (k * y)) + -(k ^ 2) * (Real.cos (k * x) * Real.cos (k * y)))
      = 2 * k ^ 2 * (Real.cos (k * x) * Real.cos (k * y)) := by
  constructor
  · refine ((((dsin k x).const_mul k).neg).mul_const (Real.cos (k * y))).congr_deriv ?_
    ring
  · ring

/-- With |H| ≤ U·W (Cauchy–Schwarz) and k₁ U ≤ W: |H| ≤ W²/k₁. -/
theorem helicity_bound (H U W k1 : ℝ) (hk : 0 < k1) (hW : 0 ≤ W) (h1 : |H| ≤ U * W) (h2 : k1 * U ≤ W) :
    |H| ≤ W ^ 2 / k1 := by
  rw [le_div_iff₀ hk]
  have a : |H| * k1 ≤ U * W * k1 := mul_le_mul_of_nonneg_right h1 hk.le
  have b : (k1 * U) * W ≤ W * W := mul_le_mul_of_nonneg_right h2 hW
  nlinarith

theorem bernoulli_tube (p p0 ρ u0 a b : ℝ)
    (h : p + 1 / 2 * ρ * u0 ^ 2 * (a ^ 2 + b ^ 2) = p0 + 1 / 2 * ρ * u0 ^ 2 * (1 ^ 2 + 0 ^ 2)) :
    p - p0 = 1 / 2 * ρ * u0 ^ 2 * (1 - a ^ 2 - b ^ 2) := by
  linear_combination h

theorem water_example :
    0.394 < 1e-6 * (2 * π / 0.01) ^ 2 ∧ 1e-6 * (2 * π / 0.01) ^ 2 < 0.395 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have a : (9.869 : ℝ) < π ^ 2 := by nlinarith
  have b : π ^ 2 < (9.8697 : ℝ) := by nlinarith
  have e : 1e-6 * (2 * π / 0.01) ^ 2 = 0.04 * π ^ 2 := by ring
  rw [e]
  constructor <;> linarith

end

end WikiPhysics.BeltramiFlow
