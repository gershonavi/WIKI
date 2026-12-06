import WikiPhysics.Basic

/-!
# Vector (mathematics and physics) — the Foucault pendulum as a dot product

* Experimental axiom: precession rate of a short driven Foucault pendulum at 26.9208° S (Blumenau, Brazil),
  6.8 ± 0.3 °/h (Scatena & Cammarosano, Rev. Bras. Ensino Fís. 48, e20260135 (2026)).
* Theory: only the component of Earth's angular velocity along the local vertical turns the swing plane:
  Ω·n̂ = |Ω| sin φ = (360/23.9344696) × sin 26.9208° = 6.810 °/h — inside.
* Excluded: no rotation (0), the full magnitude |Ω| = 15.041 °/h (direction ignored), the horizontal
  component |Ω| cos φ = 13.41 °/h. (Using the solar day, 6.79 °/h, is not excluded by this bar.)
* Worked identities: the 3-4-5 force sum, work as a dot product, torque as a cross product,
  the rotation preserving length, the invariant interval, the four-momentum energy.
-/

namespace WikiPhysics.VectorPhysics

/-- Scatena & Cammarosano 2026: 6.8 ± 0.3 °/h. -/
axiom precession : ℝ
axiom precession_measured : (pm 6.8 0.3).mem precession

/-- With sin 26.9208° ∈ (0.4527, 0.4528) the dot-product prediction lies in the bar. -/
theorem dot_product_within_error_bar (s : ℝ) (h1 : 0.4527 < s) (h2 : s < 0.4528) :
    (pm 6.8 0.3).mem (360 / 23.9344696 * s) := by
  constructor <;> norm_num <;> nlinarith

theorem no_rotation_excluded : ¬ (pm 6.8 0.3).mem 0 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem magnitude_only_excluded : ¬ (pm 6.8 0.3).mem (360 / 23.9344696) := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem horizontal_component_excluded (c : ℝ) (h1 : 0.8916 < c) (h2 : c < 0.8917) :
    ¬ (pm 6.8 0.3).mem (360 / 23.9344696 * c) := by
  rintro ⟨_, h⟩; change _ ≤ (6.8:ℝ) + 0.3 at h; nlinarith

/-- |(3,0) + (0,4)| = 5. -/
theorem force_sum : Real.sqrt ((3 + 0) ^ 2 + (0 + 4) ^ 2) = 5 := by
  rw [show ((3:ℝ) + 0) ^ 2 + (0 + 4) ^ 2 = 5 ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- W = F·d = (3,4,0)·(2,0,1) = 6 J; τ_z = x F_y − y F_x = 0.3·20 = 6 N·m. -/
theorem work_and_torque : (3:ℝ) * 2 + 4 * 0 + 0 * 1 = 6 ∧ (0.3:ℝ) * 20 - 0 * 0 = 6 := by
  constructor <;> norm_num

/-- A rotation preserves length: (x cos θ + y sin θ)² + (−x sin θ + y cos θ)² = x² + y². -/
theorem rotation_preserves_length (x y θ : ℝ) :
    (x * Real.cos θ + y * Real.sin θ) ^ 2 + (-x * Real.sin θ + y * Real.cos θ) ^ 2 = x ^ 2 + y ^ 2 := by
  have h := Real.sin_sq_add_cos_sq θ
  linear_combination (x ^ 2 + y ^ 2) * h

/-- Lorentz boost preserves t² − x² (c = 1) for γ²(1 − v²) = 1. -/
theorem interval_invariant (t x v γ : ℝ) (hγ : γ ^ 2 * (1 - v ^ 2) = 1) :
    (γ * (t - v * x)) ^ 2 - (γ * (x - v * t)) ^ 2 = t ^ 2 - x ^ 2 := by
  linear_combination (t ^ 2 - x ^ 2) * hγ

theorem boost_example : (1.25:ℝ) ^ 2 * (1 - 0.6 ^ 2) = 1 ∧ (1.25:ℝ) * (1 - 0.6 * 0.6) = 0.8 := by
  constructor <;> norm_num

/-- E = √(p² + m²) for p = 3 GeV, m = 0.938 GeV: 3.1432 < E < 3.1433. -/
theorem four_momentum : 3.1432 < Real.sqrt (3 ^ 2 + 0.938 ^ 2) ∧ Real.sqrt (3 ^ 2 + 0.938 ^ 2) < 3.1433 := by
  constructor
  · exact Real.lt_sqrt_of_sq_lt (by norm_num)
  · exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

end WikiPhysics.VectorPhysics
