import WikiPhysics.Basic

/-!
# Rayleigh problem (בעיית ריילי)

* **Similarity ODE.** With f′(η) = −C·E(η) and f″(η) = C·(η/2)·E(η) (E = e^{−η²/4}, the derivative of the
  erfc profile), f″ + (η/2) f′ = 0 identically.
* **The Gaussian derivative**, checked with Mathlib's calculus: d/dx [−C·e^{−x²/4}] = C·(x/2)·e^{−x²/4}.
* **Boundary-layer thickness** δ₉₉ = 3.6428 √(νt) (erfc(1.8214) = 0.01): water (ν = 10⁻⁶ m²/s) after 1 s —
  δ² between (3.64 mm)² and (3.65 mm)²; after 60 s δ between 28.2 and 28.3 mm; air (ν = 1.5·10⁻⁵) after 1 s between 14.1 and 14.2 mm.
* **Stokes' second problem.** Penetration depth √(2ν/ω) for water at 1 Hz: δ² = 2·10⁻⁶/(2π), between (0.564 mm)² and (0.565 mm)².
* **Rotating cylinder, t → ∞.** Outside the cylinder the steady flow is the free vortex v = Ωa²/r: r·v is constant
  (zero vorticity), and v = Ωa at r = a.
-/

namespace WikiPhysics.RayleighProblem

theorem similarity_ode (C η E : ℝ) : C * (η / 2) * E + η / 2 * (-C * E) = 0 := by ring

theorem gaussian_deriv (C x : ℝ) :
    HasDerivAt (fun y : ℝ => -C * Real.exp (-y ^ 2 / 4)) (C * (x / 2) * Real.exp (-x ^ 2 / 4)) x := by
  have h1 : HasDerivAt (fun y : ℝ => -y ^ 2 / 4) (-(2 * x) / 4) x := by
    have h := ((hasDerivAt_id x).mul (hasDerivAt_id x)).neg.div_const 4
    have e : (fun y : ℝ => -(id y * id y) / 4) = (fun y : ℝ => -y ^ 2 / 4) := by
      funext y; simp [pow_two]
    rw [e] at h
    convert h using 1
    simp; ring
  have h2 := ((Real.hasDerivAt_exp (-x ^ 2 / 4)).comp x h1).const_mul (-C)
  convert h2 using 1
  ring

theorem water_1s : (3.64e-3 : ℝ) ^ 2 < 3.6428 ^ 2 * (1e-6 * 1) ∧ (3.6428 : ℝ) ^ 2 * (1e-6 * 1) < (3.65e-3) ^ 2 := by
  constructor <;> norm_num

theorem water_60s : (28.2e-3 : ℝ) ^ 2 < 3.6428 ^ 2 * (1e-6 * 60) ∧ (3.6428 : ℝ) ^ 2 * (1e-6 * 60) < (28.3e-3) ^ 2 := by
  constructor <;> norm_num

theorem air_1s : (14.1e-3 : ℝ) ^ 2 < 3.6428 ^ 2 * (1.5e-5 * 1) ∧ (3.6428 : ℝ) ^ 2 * (1.5e-5 * 1) < (14.2e-3) ^ 2 := by
  constructor <;> norm_num

theorem stokes_second : (0.564e-3 : ℝ) ^ 2 < 2e-6 / (2 * Real.pi) ∧ 2e-6 / (2 * Real.pi) < (0.565e-3 : ℝ) ^ 2 := by
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  have hp : (0 : ℝ) < 2 * Real.pi := by positivity
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

theorem free_vortex (Ω a r : ℝ) (hr : r ≠ 0) : r * (Ω * a ^ 2 / r) = Ω * a ^ 2 ∧ Ω * a ^ 2 / a = Ω * a ∨ a = 0 := by
  by_cases ha : a = 0
  · right; exact ha
  · left
    constructor
    · field_simp
    · field_simp; ring

end WikiPhysics.RayleighProblem
