import WikiPhysics.Basic

/-!
# זרימת ברמן — the porous-channel similarity solution

The reduced equation is `f'''' + Re (f'² − f f'')' = 0` with `f(0) = f''(0) = 0`, `f(1) = 1`,
`f'(1) = 0`. We verify, with genuine derivatives (`HasDerivAt`):

* the Stokes solution `f₀ = (3η − η³)/2` and its derivatives;
* the first-order correction `f₁ = (3η³ − 2η − η⁷)/280`, which satisfies
  `f₁'''' = −(f₀'² − f₀ f₀'')'` and the homogeneous boundary conditions;
* the injection limit `f = sin(πη/2)`, for which `f'² − f f''` is the constant `π²/4`.

Derivatives are named `g0 … g3` (for f₀) and `h0 … h4` (for f₁).
-/

namespace WikiPhysics.BermanFlow
open WikiPhysics

/-- Monomial derivative: `d/dη (a η^(n+1)) = a (n+1) η^n`. -/
theorem d_mono (a : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => a * y ^ (n + 1)) (a * ((n + 1 : ℝ) * x ^ n)) x :=
  ((hasDerivAt_pow (n + 1) x).const_mul a).congr_deriv (by rw [Nat.add_sub_cancel]; push_cast; ring)

/-! ### The Stokes (Re = 0) solution: g0 = f₀, g1 = f₀', g2 = f₀'', g3 = f₀''' -/

noncomputable def g0 (y : ℝ) : ℝ := (3 * y - y ^ 3) / 2
noncomputable def g1 (y : ℝ) : ℝ := (3 - 3 * y ^ 2) / 2
noncomputable def g2 (y : ℝ) : ℝ := -3 * y
noncomputable def g3 (_ : ℝ) : ℝ := -3

theorem g0_deriv (x : ℝ) : HasDerivAt g0 (g1 x) x := by
  have h := (d_mono (3 / 2) 0 x).add (d_mono (-1 / 2) 2 x)
  have ef : g0 = fun y => 3 / 2 * y ^ (0 + 1) + -1 / 2 * y ^ (2 + 1) := by
    funext y; simp only [g0]; ring
  rw [ef]
  exact h.congr_deriv (by simp only [g1]; push_cast; ring)

theorem g1_deriv (x : ℝ) : HasDerivAt g1 (g2 x) x := by
  have h := (hasDerivAt_const x (3 / 2 : ℝ)).add (d_mono (-3 / 2) 1 x)
  have ef : g1 = fun y => (3 / 2 : ℝ) + -3 / 2 * y ^ (1 + 1) := by
    funext y; simp only [g1]; ring
  rw [ef]
  exact h.congr_deriv (by simp only [g2]; push_cast; ring)

theorem g2_deriv (x : ℝ) : HasDerivAt g2 (g3 x) x := by
  have h := d_mono (-3) 0 x
  have ef : g2 = fun y => (-3 : ℝ) * y ^ (0 + 1) := by
    funext y; simp only [g2]; ring
  rw [ef]
  exact h.congr_deriv (by simp only [g3]; push_cast; ring)

theorem g_bc : g0 0 = 0 ∧ g2 0 = 0 ∧ g0 1 = 1 ∧ g1 1 = 0 := by
  simp only [g0, g1, g2]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-- The nonlinear combination for f₀ is `f₀'² − f₀ f₀'' = 9/4 + (3/4) η⁴`. -/
theorem g_combo (y : ℝ) : g1 y ^ 2 - g0 y * g2 y = 9 / 4 + 3 / 4 * y ^ 4 := by
  simp only [g0, g1, g2]; ring

/-- Its derivative is `3 η³`. -/
theorem g_combo_deriv (x : ℝ) :
    HasDerivAt (fun y => g1 y ^ 2 - g0 y * g2 y) (3 * x ^ 3) x := by
  have h := (hasDerivAt_const x (9 / 4 : ℝ)).add (d_mono (3 / 4) 3 x)
  have e : (fun y => g1 y ^ 2 - g0 y * g2 y) = (fun y => (9 / 4 : ℝ) + 3 / 4 * y ^ (3 + 1)) := by
    funext y; rw [g_combo]; ring
  rw [e]
  exact h.congr_deriv (by push_cast; ring)

/-! ### First-order correction: h0 = f₁, …, h4 = f₁'''' -/

noncomputable def h0 (y : ℝ) : ℝ := (3 * y ^ 3 - 2 * y - y ^ 7) / 280
noncomputable def h1 (y : ℝ) : ℝ := (9 * y ^ 2 - 2 - 7 * y ^ 6) / 280
noncomputable def h2 (y : ℝ) : ℝ := (18 * y - 42 * y ^ 5) / 280
noncomputable def h3 (y : ℝ) : ℝ := (18 - 210 * y ^ 4) / 280
noncomputable def h4 (y : ℝ) : ℝ := -840 * y ^ 3 / 280

theorem h0_deriv (x : ℝ) : HasDerivAt h0 (h1 x) x := by
  have h := ((d_mono (3 / 280) 2 x).add (d_mono (-2 / 280) 0 x)).add (d_mono (-1 / 280) 6 x)
  have ef : h0 = fun y => 3 / 280 * y ^ (2 + 1) + -2 / 280 * y ^ (0 + 1) + -1 / 280 * y ^ (6 + 1) := by
    funext y; simp only [h0]; ring
  rw [ef]
  exact h.congr_deriv (by simp only [h1]; push_cast; ring)

theorem h1_deriv (x : ℝ) : HasDerivAt h1 (h2 x) x := by
  have h := ((d_mono (9 / 280) 1 x).add (hasDerivAt_const x (-2 / 280 : ℝ))).add
    (d_mono (-7 / 280) 5 x)
  have ef : h1 = fun y => 9 / 280 * y ^ (1 + 1) + (-2 / 280 : ℝ) + -7 / 280 * y ^ (5 + 1) := by
    funext y; simp only [h1]; ring
  rw [ef]
  exact h.congr_deriv (by simp only [h2]; push_cast; ring)

theorem h2_deriv (x : ℝ) : HasDerivAt h2 (h3 x) x := by
  have h := (d_mono (18 / 280) 0 x).add (d_mono (-42 / 280) 4 x)
  have ef : h2 = fun y => 18 / 280 * y ^ (0 + 1) + -42 / 280 * y ^ (4 + 1) := by
    funext y; simp only [h2]; ring
  rw [ef]
  exact h.congr_deriv (by simp only [h3]; push_cast; ring)

theorem h3_deriv (x : ℝ) : HasDerivAt h3 (h4 x) x := by
  have h := (hasDerivAt_const x (18 / 280 : ℝ)).add (d_mono (-210 / 280) 3 x)
  have ef : h3 = fun y => (18 / 280 : ℝ) + -210 / 280 * y ^ (3 + 1) := by
    funext y; simp only [h3]; ring
  rw [ef]
  exact h.congr_deriv (by simp only [h4]; push_cast; ring)

/-- The O(Re) equation: `f₁'''' = −(f₀'² − f₀ f₀'')' = −3η³`. -/
theorem h_equation (y : ℝ) : h4 y = -(3 * y ^ 3) := by
  simp only [h4]; ring

/-- Homogeneous boundary conditions for the correction. -/
theorem h_bc : h0 0 = 0 ∧ h2 0 = 0 ∧ h0 1 = 0 ∧ h1 1 = 0 := by
  simp only [h0, h1, h2]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-- Centre-line axial velocity to first order: `f'(0) = 3/2 − Re/140`. -/
theorem centreline : g1 0 = 3 / 2 ∧ h1 0 = -1 / 140 := by
  simp only [g1, h1]
  constructor <;> norm_num

/-! ### Strong injection, Re → −∞ -/

/-- For `f = sin(πη/2)`: `f' = (π/2) cos(πη/2)`, `f'' = −(π/2)² sin(πη/2)`, and
`f'² − f f'' = π²/4`, a constant (so the inviscid equation `Re(f'² − f f'') = C` holds). -/
theorem injection_combo (y : ℝ) :
    (Real.pi / 2 * Real.cos (Real.pi / 2 * y)) ^ 2 -
      Real.sin (Real.pi / 2 * y) * (-(Real.pi / 2) ^ 2 * Real.sin (Real.pi / 2 * y)) =
      Real.pi ^ 2 / 4 := by
  have h := Real.sin_sq_add_cos_sq (Real.pi / 2 * y)
  linear_combination (Real.pi ^ 2 / 4) * h

theorem injection_bc :
    Real.sin (Real.pi / 2 * 0) = 0 ∧ Real.sin (Real.pi / 2 * 1) = 1 ∧
    Real.pi / 2 * Real.cos (Real.pi / 2 * 1) = 0 := by
  refine ⟨by simp, by simp, by simp⟩

/-- At the centre the injection profile reaches `π/2 ≈ 1.571`, above the Stokes value 1.5. -/
theorem injection_centre : (1.5 : ℝ) < Real.pi / 2 := by
  have := Real.pi_gt_three; linarith

end WikiPhysics.BermanFlow
