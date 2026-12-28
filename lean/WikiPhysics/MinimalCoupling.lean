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
* `relativistic_energy`: γmv² + mc²/γ = γmc²; `megavolt`; `two_gauges`; `landau_complete_square`; `level_spacing`; `aharonov_bohm`; `london_depth`; `schwinger`.
* `hubble_friction`: (a³ f)'/a³ = f' + 3 (a'/a) f.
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

theorem relativistic_energy (m v c g : ℝ) (hg : g ≠ 0) (h : g ^ 2 * (c ^ 2 - v ^ 2) = c ^ 2) :
    g * m * v ^ 2 + m * c ^ 2 / g = g * m * c ^ 2 := by
  have e : m * c ^ 2 / g = g * m * (c ^ 2 - v ^ 2) := by
    rw [div_eq_iff hg]; linear_combination (-m) * h
  rw [e]; ring
theorem megavolt : |(1.511 / 0.511 : ℝ) - 2.957| < 0.001 ∧ (0.940 : ℝ) ^ 2 < 1 - (0.511 / 1.511) ^ 2 ∧
    1 - (0.511 / 1.511) ^ 2 < (0.942 : ℝ) ^ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_lt]; constructor <;> norm_num
  · norm_num
  · norm_num
/-- the two potentials differ by the gradient (By/2, Bx/2) of Bxy/2 -/
theorem two_gauges (B x y : ℝ) : 0 - (-(B * y / 2)) = B * y / 2 ∧ B * x - B * x / 2 = B * x / 2 := by constructor <;> ring
theorem landau_complete_square (py q B x : ℝ) (h : q * B ≠ 0) :
    (py - q * (B * x)) ^ 2 = (q * B) ^ 2 * (x - py / (q * B)) ^ 2 := by
  have e : (q * B) * (py / (q * B)) = py := mul_div_cancel₀ py h
  calc (py - q * (B * x)) ^ 2 = ((q * B) * (py / (q * B)) - q * (B * x)) ^ 2 := by rw [e]
    _ = _ := by ring
theorem level_spacing : |(1.0546e-34 * 1.6022e-19 * 10 / 9.1094e-31 / 1.6022e-19 * 1000 : ℝ) - 1.158| < 0.001 := by
  rw [abs_lt]; constructor <;> norm_num
theorem aharonov_bohm : |(3.1416e-15 / 4.1357e-15 : ℝ) - 0.76| < 0.001 := by rw [abs_lt]; constructor <;> norm_num
theorem london_depth : (16.7e-9 : ℝ) ^ 2 < 9.1094e-31 / (1.25664e-6 * 1e29 * (1.6022e-19) ^ 2) ∧
    9.1094e-31 / (1.25664e-6 * 1e29 * (1.6022e-19) ^ 2) < (16.9e-9 : ℝ) ^ 2 := by constructor <;> norm_num
theorem schwinger : |(2 * (1 + 1 / 137.036 / (2 * 3.14159)) : ℝ) - 2.00232| < 0.00001 := by
  rw [abs_lt]; constructor <;> norm_num

theorem hubble_friction (a f a' f' t : ℝ) (A F : ℝ → ℝ) (hA : HasDerivAt A a' t) (hF : HasDerivAt F f' t)
    (h1 : A t = a) (h2 : F t = f) (ha : a ≠ 0) :
    HasDerivAt (fun s => A s ^ 3 * F s) (a ^ 3 * (f' + 3 * (a' / a) * f)) t := by
  have h := (hA.pow 3).mul hF
  refine h.congr_deriv ?_
  have e : a ^ 3 * (a' / a) = a ^ 2 * a' := by field_simp
  have k : (3 : ℕ) - 1 = 2 := rfl
  calc _ = 3 * (a ^ 2 * a') * f + a ^ 3 * f' := by
        show ((3 : ℕ) : ℝ) * A t ^ (3 - 1) * a' * F t + A t ^ 3 * f' = _
        rw [h1, h2, k]; push_cast; ring
    _ = 3 * (a ^ 3 * (a' / a)) * f + a ^ 3 * f' := by rw [e]
    _ = _ := by ring

end

end WikiPhysics.MinimalCoupling
