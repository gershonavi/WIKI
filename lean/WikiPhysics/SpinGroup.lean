import WikiPhysics.Basic

/-!
# Spin group (חבורת ספין)

* **Measured value (axiom).** Neutron interferometry (Werner, Colella, Overhauser and Eagen,
  1975): the precession angle after which the interference pattern of a spin-1/2 beam repeats
  was measured as `704° ± 38°`. Axiom with that published bar (quoted from memory).
* **Theory vs experiment.**
  - `spinor_period_within_error_bar`: the spin-group prediction, period `4π = 720°`, lies in the bar.
  - `vector_period_outside_error_bar`: a vector (SO(3)) period of `360°` is excluded.
* **Exact algebra (quaternions as 4-tuples).**
  - `qmul` is the Hamilton product; `k_mul_i`: `k i = j`; `i_mul_i`: `i² = −1`.
  - `rotate_i`: conjugating `i` by `q = (c, 0, 0, s)` gives `(0, c² − s², 2cs, 0)`;
    `half_angle_rotation`: with `c = cos(θ/2)`, `s = sin(θ/2)` this is `(0, cos θ, sin θ, 0)`,
    the rotation of `x` by `θ` about `z`.
  - `minus_q_same_rotation`: `q` and `−q` give the same rotation (the kernel `{±1}`).
  - `full_turn`: at `θ = 2π` the quaternion is `(−1, 0, 0, 0)`; `double_turn`: at `4π` it is `1`.
  - `four_squares`: Euler's four-square identity `|pq|² = |p|²|q|²`, so unit quaternions are
    closed under multiplication.
* **Numbers.** `dim Spin(n) = n(n−1)/2` equals 3, 6, 10, 15 for `n = 3…6`, the dimensions of
  SU(2), SU(2)×SU(2), Sp(2), SU(4); orders of the binary polyhedral groups `2·12, 2·24, 2·60`.
* **Not checked.** The Clifford-algebra construction in general, simple connectedness, the
  centre table and the indefinite-signature isomorphisms.
-/

namespace WikiPhysics.SpinGroup
open WikiPhysics

noncomputable section

/-- Measured period (degrees) of the neutron interference pattern. -/
axiom period_meas : ℝ
/-- `704 ± 38` degrees (published bar, quoted from memory). -/
axiom period_meas_bar : (pm 704 38).mem period_meas

theorem spinor_period_within_error_bar : (pm 704 38).mem 720 := by
  unfold pm Bar.mem; constructor <;> norm_num

theorem vector_period_outside_error_bar : ¬ (pm 704 38).mem 360 := by
  unfold pm Bar.mem; norm_num

/-! ## Quaternions as 4-tuples `(a, b, c, d) = a + b i + c j + d k` -/

/-- Hamilton product. -/
def qmul (p q : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (p.1 * q.1 - p.2.1 * q.2.1 - p.2.2.1 * q.2.2.1 - p.2.2.2 * q.2.2.2,
   p.1 * q.2.1 + p.2.1 * q.1 + p.2.2.1 * q.2.2.2 - p.2.2.2 * q.2.2.1,
   p.1 * q.2.2.1 - p.2.1 * q.2.2.2 + p.2.2.1 * q.1 + p.2.2.2 * q.2.1,
   p.1 * q.2.2.2 + p.2.1 * q.2.2.1 - p.2.2.1 * q.2.1 + p.2.2.2 * q.1)

/-- Squared norm. -/
def qnorm2 (p : ℝ × ℝ × ℝ × ℝ) : ℝ := p.1 ^ 2 + p.2.1 ^ 2 + p.2.2.1 ^ 2 + p.2.2.2 ^ 2

theorem k_mul_i : qmul (0, 0, 0, 1) (0, 1, 0, 0) = (0, 0, 1, 0) := by
  simp [qmul]

theorem i_mul_i : qmul (0, 1, 0, 0) (0, 1, 0, 0) = (-1, 0, 0, 0) := by
  simp [qmul]

theorem rotate_i (c s : ℝ) :
    qmul (qmul (c, 0, 0, s) (0, 1, 0, 0)) (c, 0, 0, -s) = (0, c ^ 2 - s ^ 2, 2 * c * s, 0) := by
  simp only [qmul, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring, by ring⟩

theorem half_angle_rotation (θ : ℝ) :
    qmul (qmul (Real.cos (θ / 2), 0, 0, Real.sin (θ / 2)) (0, 1, 0, 0))
        (Real.cos (θ / 2), 0, 0, -Real.sin (θ / 2)) = (0, Real.cos θ, Real.sin θ, 0) := by
  rw [rotate_i]
  have hc : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
    have h1 := Real.cos_two_mul (θ / 2)
    have h2 := Real.sin_sq_add_cos_sq (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h1
    rw [h1]; linarith
  have hs : Real.sin θ = 2 * Real.cos (θ / 2) * Real.sin (θ / 2) := by
    have := Real.sin_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at this
    rw [this]; ring
  rw [hc, hs]

theorem minus_q_same_rotation (c s : ℝ) :
    qmul (qmul (-c, 0, 0, -s) (0, 1, 0, 0)) (-c, 0, 0, s) =
      qmul (qmul (c, 0, 0, s) (0, 1, 0, 0)) (c, 0, 0, -s) := by
  simp only [qmul, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring, by ring⟩

theorem full_turn : (Real.cos (2 * Real.pi / 2), Real.sin (2 * Real.pi / 2)) = ((-1 : ℝ), (0 : ℝ)) := by
  rw [show 2 * Real.pi / 2 = Real.pi by ring, Real.cos_pi, Real.sin_pi]

theorem double_turn : (Real.cos (4 * Real.pi / 2), Real.sin (4 * Real.pi / 2)) = ((1 : ℝ), (0 : ℝ)) := by
  rw [show 4 * Real.pi / 2 = 2 * Real.pi by ring, Real.cos_two_pi, Real.sin_two_pi]

theorem four_squares (p q : ℝ × ℝ × ℝ × ℝ) : qnorm2 (qmul p q) = qnorm2 p * qnorm2 q := by
  simp only [qnorm2, qmul]
  ring

/-! ## Numbers -/

theorem spin_dims : (3 * 2 / 2 : ℕ) = 3 ∧ (4 * 3 / 2 : ℕ) = 6 ∧ (5 * 4 / 2 : ℕ) = 10 ∧
    (6 * 5 / 2 : ℕ) = 15 ∧ (4 ^ 2 - 1 : ℕ) = 15 ∧ (2 * (2 * 2 + 1) : ℕ) = 10 := by
  norm_num

theorem binary_polyhedral : (2 * 12 : ℕ) = 24 ∧ (2 * 24 : ℕ) = 48 ∧ (2 * 60 : ℕ) = 120 := by
  norm_num

end

end WikiPhysics.SpinGroup
