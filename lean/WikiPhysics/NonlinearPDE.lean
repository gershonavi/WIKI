import WikiPhysics.Basic

/-!
# Nonlinear partial differential equation (משוואה דיפרנציאלית חלקית לא ליניארית)

* Inviscid Burgers u_t + u u_x = 0: u = x/(1 + t) is a solution; 2u is not (no superposition).
* Cole–Hopf: u = −2ν φ_x/φ with φ_t = ν φ_xx solves u_t + u u_x = ν u_xx (checked as an algebraic
  identity in φ, φ_x, φ_xx, φ_xxx).
* KdV u_t + 6uu_x + u_xxx = 0, travelling wave u = A sech²(κξ): with s = sech, t = tanh
  (s′ = −κst, t′ = κs², t² = 1 − s²) one gets u″ = 2Aκ²s²(2 − 3s²), and the integrated ODE
  −cu + 3u² + u″ = 0 holds iff c = 4κ², A = 2κ² = c/2.
* Russell's empirical law c² = g(h + a) vs. KdV c = √(gh)(1 + a/2h): (1 + ε/2)² − (1 + ε) = ε²/4.
-/

namespace WikiPhysics.NonlinearPDE

open Real

theorem burgers_ut (x t : ℝ) (ht : 1 + t ≠ 0) :
    HasDerivAt (fun s => x / (1 + s)) (-x / (1 + t) ^ 2) t := by
  have h1 : HasDerivAt (fun s => 1 + s) 1 t := (hasDerivAt_id t).const_add 1
  have h2 := (hasDerivAt_const t x).div h1 ht
  convert h2 using 1; ring

theorem burgers_ux (x t : ℝ) : HasDerivAt (fun y => y / (1 + t)) (1 / (1 + t)) x :=
  (hasDerivAt_id' x).div_const (1 + t)

theorem burgers_solution (x t : ℝ) : -x / (1 + t) ^ 2 + x / (1 + t) * (1 / (1 + t)) = 0 := by
  generalize 1 + t = w; ring

theorem superposition_fails (x t : ℝ) (hx : x ≠ 0) (ht : 1 + t ≠ 0) :
    -(2 * x) / (1 + t) ^ 2 + 2 * x / (1 + t) * (2 / (1 + t)) ≠ 0 := by
  rw [show -(2 * x) / (1 + t) ^ 2 + 2 * x / (1 + t) * (2 / (1 + t)) = 2 * x / (1 + t) ^ 2 by generalize 1 + t = w; ring]
  exact div_ne_zero (mul_ne_zero two_ne_zero hx) (pow_ne_zero 2 ht)

/-- Cole–Hopf. With p = φ_x, q = φ_xx, r = φ_xxx and φ_t = νq, φ_tx = νr:
u = −2νp/φ, u_x = −2ν(qφ − p²)/φ², u_t = −2ν(νr φ − p νq)/φ²,
u_xx = −2ν[(rφ − pq)/φ² − 2p(qφ − p²)/φ³]. -/
theorem cole_hopf (ν φ p q r : ℝ) :
    (-2 * ν * (ν * r * φ - p * (ν * q)) / φ ^ 2)
      + (-2 * ν * p / φ) * (-2 * ν * (q * φ - p ^ 2) / φ ^ 2)
      - ν * (-2 * ν * ((r * φ - p * q) / φ ^ 2 - 2 * p * (q * φ - p ^ 2) / φ ^ 3)) = 0 := by
  ring

theorem kdv_second_derivative (A κ s t : ℝ) (ht2 : t ^ 2 = 1 - s ^ 2) :
    -2 * A * κ * (2 * s * (-κ * s * t) * t + s ^ 2 * (κ * s ^ 2)) = 2 * A * κ ^ 2 * s ^ 2 * (2 - 3 * s ^ 2) := by
  linear_combination (4 * A * κ ^ 2 * s ^ 2) * ht2

theorem kdv_soliton_ode (κ s : ℝ) :
    -(4 * κ ^ 2) * (2 * κ ^ 2 * s ^ 2) + 3 * (2 * κ ^ 2 * s ^ 2) ^ 2
      + 2 * (2 * κ ^ 2) * κ ^ 2 * s ^ 2 * (2 - 3 * s ^ 2) = 0 := by ring

/-- Conversely, if the ODE holds for every s, then c = 4κ² and A = 2κ² (for A, κ ≠ 0):
the coefficients of s² and s⁴ must vanish. -/
theorem kdv_amplitude_speed (A c κ : ℝ) (hA : A ≠ 0)
    (h2 : -c * A + 4 * A * κ ^ 2 = 0) (h4 : 3 * A ^ 2 - 6 * A * κ ^ 2 = 0) :
    c = 4 * κ ^ 2 ∧ A = 2 * κ ^ 2 := by
  constructor
  · have : A * (4 * κ ^ 2 - c) = 0 := by linear_combination h2
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hA
    · linarith
  · have : A * (3 * A - 6 * κ ^ 2) = 0 := by linear_combination h4
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hA
    · linarith

theorem russell_vs_kdv (ε : ℝ) : (1 + ε / 2) ^ 2 - (1 + ε) = ε ^ 2 / 4 := by ring

end WikiPhysics.NonlinearPDE
