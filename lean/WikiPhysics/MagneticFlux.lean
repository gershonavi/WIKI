import WikiPhysics.Basic

/-!
# Magnetic flux (שטף מגנטי)

* Rotating coil: Φ(t) = B A cos(ωt) ⇒ emf = −N dΦ/dt = N B A ω sin(ωt);
  100 turns, 0.5 T, 0.01 m², 50 Hz: peak 50π ≈ 157 V.
* Sliding rod: Φ = B L x ⇒ emf = B L v.
* Uniform field through the six faces of a cube: total flux zero.
* Long solenoid: L = N Φ / I = μ₀ N² A / ℓ.
* 1 maxwell = 10⁻⁸ Wb.
-/

namespace WikiPhysics.MagneticFlux

open Real

/-- Flux linkage of a rotating coil and its time derivative. -/
theorem rotating_coil (N B A ω t : ℝ) :
    HasDerivAt (fun s => N * (B * A * cos (ω * s))) (-(N * B * A * ω * sin (ω * t))) t := by
  have h := ((hasDerivAt_id t).const_mul ω).cos
  have h2 := (h.const_mul (B * A)).const_mul N
  convert h2 using 1 <;>
    first
    | rfl
    | (funext s; simp)
    | (simp; ring1)
    | simp
    | ring1

/-- Peak emf N B A ω with ω = 2π·50. -/
theorem generator_peak : 156 < 100 * 0.5 * 0.01 * (2 * π * 50) ∧
    100 * 0.5 * 0.01 * (2 * π * 50) < 158 := by
  have h1 := Real.pi_gt_d2
  have h2 := Real.pi_lt_d2
  constructor <;> nlinarith

/-- Sliding rod: d/dt (B L x(t)) = B L v when x has derivative v. -/
theorem sliding_rod (B L v : ℝ) (x : ℝ → ℝ) (t : ℝ) (hx : HasDerivAt x v t) :
    HasDerivAt (fun s => B * L * x s) (B * L * v) t :=
  hx.const_mul (B * L)

theorem rod_example : (1.0 : ℝ) * 0.2 * 10 = 2 := by norm_num

/-- Constant field through a cube of side a: faces ±x, ±y, ±z with outward normals. -/
theorem cube_flux (Bx By Bz a : ℝ) :
    (Bx * a ^ 2 + (-Bx) * a ^ 2) + (By * a ^ 2 + (-By) * a ^ 2) + (Bz * a ^ 2 + (-Bz) * a ^ 2) = 0 := by
  ring

/-- Solenoid: B = μ₀ N I / ℓ, Φ = B A, L = N Φ / I = μ₀ N² A / ℓ. -/
theorem solenoid_inductance (μ₀ N I ℓ A : ℝ) (hI : I ≠ 0) (hℓ : ℓ ≠ 0) :
    N * (μ₀ * N * I / ℓ * A) / I = μ₀ * N ^ 2 * A / ℓ := by
  field_simp

/-- 1 Mx = 1 G·cm² = 10⁻⁴ T · 10⁻⁴ m² = 10⁻⁸ Wb. -/
theorem maxwell : (1e-4 : ℝ) * 1e-4 = 1e-8 := by norm_num

end WikiPhysics.MagneticFlux
