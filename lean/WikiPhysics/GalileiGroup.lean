import WikiPhysics.Basic

/-!
# Galilei group (חבורת גליליי)

**Experimental axiom** (unit 10⁸ m/s): speed of γ rays from neutral pions moving at `0.99975 c`,
`2.9977 ± 0.0004` (Alväger, Farley, Kjellman, Wallin, Phys. Lett. 12, 260, 1964; published error).
* `relativity_within_error_bar`: `c` lies inside the bar;
* `galilei_excluded`: the Galilean sum `c + u` lies far outside.

Derivations (one space dimension, matrices acting on `(x, t, 1)`): `composition`, `identity`, `inverse`,
`order_matters`, `boosts_commute`; energy and momentum under a boost: `internal_energy`, `heat_is_invariant`, and the
sticking collision `collision`. `plane_wave_phase`: the boost phase shifts the exponent of a plane wave as required.
`cocycle`: the two orders of boost and translation differ by the phase `m v a/ħ`; numbers for a neutron.

Not checked: rotations, the Lie algebra, that the phase cannot be removed (Bargmann's theorem), the contraction limit.
* `inverse_example`: a = 500, v = 20, s = 10 gives −300. `available_energy`: E − p²/(2(m+M)) = E M/(m+M). `lagrangian_shift`: ½m(u+v)² = ½mu² + mvu + ½mv². `landau_speed`: roton parameters (rounded, from memory) give 59 m/s.
-/

namespace WikiPhysics.GalileiGroup

open WikiPhysics

noncomputable section

axiom vGamma : ℝ
axiom vGamma_measured : (pm 2.9977 0.0004).mem vGamma

def c8 : ℝ := WikiPhysics.c / 1e8

theorem relativity_within_error_bar : (pm 2.9977 0.0004).mem c8 := by
  constructor
  · show (2.9977 : ℝ) - 0.0004 ≤ c8
    unfold c8 WikiPhysics.c; norm_num
  · show c8 ≤ (2.9977 : ℝ) + 0.0004
    unfold c8 WikiPhysics.c; norm_num

theorem galilei_excluded : vGamma < c8 + 0.99975 * c8 := by
  have h1 : vGamma ≤ (2.9977 : ℝ) + 0.0004 := vGamma_measured.2
  have h2 : (5.99 : ℝ) < c8 + 0.99975 * c8 := by unfold c8 WikiPhysics.c; norm_num
  linarith

def G (v a s : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![1, v, a; 0, 1, s; 0, 0, 1]

theorem composition (v' a' s' v a s : ℝ) : G v' a' s' * G v a s = G (v + v') (a + a' + v' * s) (s + s') := by
  unfold G
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring

theorem identity : G 0 0 0 = 1 := by
  unfold G
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem inverse (v a s : ℝ) : G (-v) (-a + v * s) (-s) * G v a s = 1 := by
  rw [composition, ← identity]
  congr 1 <;> ring

/-- clock shift by 10 s and boost by 20 m/s, in the two orders -/
theorem order_matters : G 20 0 0 * G 0 0 10 = G 20 200 10 ∧ G 0 0 10 * G 20 0 0 = G 20 0 10 := by
  constructor
  · rw [composition]; congr 1 <;> norm_num
  · rw [composition]; congr 1 <;> norm_num

theorem boosts_commute (v w : ℝ) : G v 0 0 * G w 0 0 = G w 0 0 * G v 0 0 := by
  rw [composition, composition]
  congr 1 <;> ring

/-- `E − P²/2M` has the same value in every frame -/
theorem internal_energy (E P M v : ℝ) (hM : M ≠ 0) :
    (E + P * v + M * v ^ 2 / 2) - (P + M * v) ^ 2 / (2 * M) = E - P ^ 2 / (2 * M) := by
  field_simp
  ring

/-- energy lost in a process that conserves P and M is the same in every frame -/
theorem heat_is_invariant (E1 E2 P M v : ℝ) :
    (E1 + P * v + M * v ^ 2 / 2) - (E2 + P * v + M * v ^ 2 / 2) = E1 - E2 := by ring

theorem collision : (1 / 2 * (4 : ℝ) ^ 2 - 1 / 2 * 2 * 2 ^ 2 = 4) ∧
    (1 / 2 * ((14 : ℝ) ^ 2 + 10 ^ 2) - 1 / 2 * 2 * 12 ^ 2 = 4) := by constructor <;> norm_num

/-- exponent (times ħ) of the boosted plane wave -/
theorem plane_wave_phase (m v p x t : ℝ) (hm : m ≠ 0) :
    (m * v * x - m * v ^ 2 / 2 * t) + (p * (x - v * t) - p ^ 2 / (2 * m) * t)
      = (p + m * v) * x - (p + m * v) ^ 2 / (2 * m) * t := by
  field_simp
  ring

/-- exponent of the boost phase at `x` minus the one at `x − a` -/
theorem cocycle (m v x a t : ℝ) :
    (m * v * x - m * v ^ 2 / 2 * t) - (m * v * (x - a) - m * v ^ 2 / 2 * t) = m * v * a := by ring

theorem neutron_phase : (0.0158 : ℝ) < 1.67493e-27 * 1 * 1e-9 / 1.0545718e-34 ∧
    1.67493e-27 * 1 * 1e-9 / 1.0545718e-34 < (0.0159 : ℝ) := by constructor <;> norm_num

theorem train : (5.0e-15 : ℝ) < 30 ^ 2 / 299792458 ^ 2 / 2 ∧ 30 ^ 2 / 299792458 ^ 2 / 2 < (5.1e-15 : ℝ) ∧
    (3.3e-13 : ℝ) < 30 * 1000 / 299792458 ^ 2 ∧ 30 * 1000 / 299792458 ^ 2 < (3.4e-13 : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

theorem inverse_example : G (-20) (-500 + 20 * 10) (-10) * G 20 500 10 = 1 := inverse 20 500 10

theorem available_energy (E m M : ℝ) (h : m + M ≠ 0) : E - 2 * m * E / (2 * (m + M)) = E * (M / (m + M)) := by
  field_simp
  ring

theorem lagrangian_shift (m u v : ℝ) : 1 / 2 * m * (u + v) ^ 2 = 1 / 2 * m * u ^ 2 + (m * v * u + 1 / 2 * m * v ^ 2) := by ring

theorem landau_speed : |(8.65 * 1.380649e-23 / (1.0545718e-34 * 1.92e10) : ℝ) - 59| < 0.1 := by rw [abs_lt]; constructor <;> norm_num

end

end WikiPhysics.GalileiGroup
