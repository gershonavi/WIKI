import WikiPhysics.Basic

/-!
# Minimal coupling (צימוד מינימלי)

**Experimental axiom:** first step of the trapped flux in superconducting tin cylinders, in units of `h/2e`: `1 ± 0.20`
(Deaver and Fairbank, Phys. Rev. Lett. 7, 43, 1961; the paper states the 20 % error).
* `pair_charge_within_error_bar`: minimal coupling with charge `q = 2e` gives the step `h/q = h/2e`: inside;
* `single_charge_excluded`: `q = e` gives twice as much: outside.

Derivations: `lorentz_force_x` (rearrangement of the Euler–Lagrange equation, partial derivatives as symbols),
`hamiltonian` (Legendre transform in one dimension), `pauli_square` (`(σₓπₓ+σ_yπ_y)² = π² + σₓσ_y[πₓ,π_y]` in any
ring), `circular_orbit` (canonical momentum is half the kinetic one).

Not checked: the commutator of the kinetic momenta, gauge covariance of the wave equation, the non-relativistic limit of the Dirac equation, the measured g-factors
(quoted as rounded values) and the gravitational case.
-/

namespace WikiPhysics.MinimalCoupling

open WikiPhysics

noncomputable section

axiom step : ℝ
axiom step_measured : (pm 1 0.20).mem step

/-- flux step for charge `q`, in units of `h/2e` -/
def fluxStep (q : ℝ) : ℝ := (WikiPhysics.h / q) / (WikiPhysics.h / (2 * WikiPhysics.e))

lemma step_two : fluxStep (2 * WikiPhysics.e) = 1 := by
  unfold fluxStep WikiPhysics.h WikiPhysics.e; norm_num
lemma step_one : fluxStep WikiPhysics.e = 2 := by
  unfold fluxStep WikiPhysics.h WikiPhysics.e; norm_num

theorem pair_charge_within_error_bar : (pm 1 0.20).mem (fluxStep (2 * WikiPhysics.e)) := by
  rw [step_two]
  constructor
  · show (1 : ℝ) - 0.20 ≤ 1
    norm_num
  · show (1 : ℝ) ≤ 1 + 0.20
    norm_num

theorem single_charge_excluded : step < fluxStep WikiPhysics.e := by
  rw [step_one]
  have h : step ≤ (1 : ℝ) + 0.20 := step_measured.2
  linarith

/-- `Aij` stands for `∂_i A_j`, `At` for `∂_t A_x`, `f` for `∂_x φ` -/
theorem lorentz_force_x (ma q vx vy vz f At Axx Axy Axz Ayx Azx : ℝ)
    (h : ma + q * (At + vx * Axx + vy * Ayx + vz * Azx) = -q * f + q * (vx * Axx + vy * Axy + vz * Axz)) :
    ma = q * (-f - At) + q * (vy * (Axy - Ayx) - vz * (Azx - Axz)) := by linarith

theorem hamiltonian (m q v A phi : ℝ) (hm : m ≠ 0) :
    (m * v + q * A) * v - (m * v ^ 2 / 2 - q * phi + q * v * A)
      = ((m * v + q * A) - q * A) ^ 2 / (2 * m) + q * phi := by
  field_simp
  ring

section
variable {K : Type*} [Ring K]

lemma swap (a p b q : K) (h : p * b = b * p) : a * p * (b * q) = a * b * (p * q) := by
  calc a * p * (b * q) = a * (p * b) * q := by simp only [mul_assoc]
    _ = a * (b * p) * q := by rw [h]
    _ = a * b * (p * q) := by simp only [mul_assoc]

theorem pauli_square (sx sy px py : K) (h1 : sx * sx = 1) (h2 : sy * sy = 1) (h3 : sy * sx = -(sx * sy))
    (a1 : px * sx = sx * px) (a2 : px * sy = sy * px) (a3 : py * sx = sx * py) (a4 : py * sy = sy * py) :
    (sx * px + sy * py) * (sx * px + sy * py) = px * px + py * py + sx * sy * (px * py - py * px) := by
  rw [add_mul, mul_add, mul_add, swap sx px sx px a1, swap sx px sy py a2, swap sy py sx px a3,
    swap sy py sy py a4, h1, h2, h3]
  noncomm_ring
end

/-- symmetric gauge: `e A = e B r/2` with `r = m v/(e B)` is half of `m v` -/
theorem circular_orbit (m v e' B : ℝ) (he : e' ≠ 0) (hB : B ≠ 0) :
    e' * (B * (m * v / (e' * B)) / 2) = m * v / 2 := by
  field_simp

theorem orbit_radius : (5.68e-4 : ℝ) < 9.1093837e-31 * 1e6 / (1.602176634e-19 * 0.01) ∧
    9.1093837e-31 * 1e6 / (1.602176634e-19 * 0.01) < (5.69e-4 : ℝ) := by constructor <;> norm_num

end

end WikiPhysics.MinimalCoupling
