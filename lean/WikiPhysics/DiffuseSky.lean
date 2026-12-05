import WikiPhysics.Basic

/-!
# קרינת שמיים מפוזרת — Rayleigh scattering and irradiance bookkeeping

* Rayleigh's `λ⁻⁴`: blue (450 nm) is scattered `(700/450)⁴ ≈ 5.85` times more than red (700 nm).
* Dimensional argument: amplitude `∝ V/(r λ²)` ⇒ intensity `∝ V²/(r² λ⁴)`; doubling `λ` cuts it 16×.
* Degree of polarization of singly scattered light `P(θ) = sin²θ/(1 + cos²θ)`: `0 ≤ P ≤ 1`, `P(π/2) = 1`.
* Isotropic sky on a tilted surface: sky view `(1 + cos β)/2` and ground view `(1 − cos β)/2`
  add up to 1; a vertical wall sees half the sky.
* Tilt factor for the beam at equinox noon: `R_b = cos(φ − β)/cos φ`; at `β = φ`, `R_b = 1/cos φ`.
-/

namespace WikiPhysics.DiffuseSky
open WikiPhysics

theorem blue_red : (5.85 : ℝ) < (700 / 450) ^ 4 ∧ ((700 / 450) ^ 4 : ℝ) < 5.86 := by
  constructor <;> norm_num

/-- Rayleigh scaling. -/
theorem rayleigh_scaling (V r l : ℝ) (hr : r ≠ 0) (hl : l ≠ 0) :
    (V / (r * l ^ 2)) ^ 2 = V ^ 2 / (r ^ 2 * l ^ 4) := by
  field_simp <;> ring

theorem doubling (l : ℝ) (hl : l ≠ 0) : (1 / (2 * l) ^ 4) / (1 / l ^ 4) = 1 / 16 := by
  field_simp <;> ring

/-- Degree of polarization. -/
noncomputable def P (θ : ℝ) : ℝ := Real.sin θ ^ 2 / (1 + Real.cos θ ^ 2)

theorem P_le_one (θ : ℝ) : P θ ≤ 1 := by
  unfold P
  have hpos : 0 < 1 + Real.cos θ ^ 2 := by positivity
  rw [div_le_one hpos]
  have := Real.sin_sq_add_cos_sq θ
  nlinarith [sq_nonneg (Real.cos θ)]

theorem P_nonneg (θ : ℝ) : 0 ≤ P θ := by unfold P; positivity

theorem P_right : P (Real.pi / 2) = 1 := by norm_num [P]

/-- Sky and ground view factors of a tilted plane add up to one. -/
theorem view_factors (β : ℝ) : (1 + Real.cos β) / 2 + (1 - Real.cos β) / 2 = 1 := by ring

theorem vertical_wall : (1 + Real.cos (Real.pi / 2)) / 2 = 1 / 2 := by norm_num

/-- Beam tilt factor at equinox noon (`δ = 0`, `h = 0`). -/
theorem Rb_equinox (φ β : ℝ) :
    (Real.sin 0 * Real.sin (φ - β) + Real.cos 0 * Real.cos 0 * Real.cos (φ - β)) /
      (Real.sin 0 * Real.sin φ + Real.cos 0 * Real.cos 0 * Real.cos φ) = Real.cos (φ - β) / Real.cos φ := by
  simp

end WikiPhysics.DiffuseSky
