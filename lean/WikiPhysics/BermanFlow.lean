import WikiPhysics.Basic

/-!
# זרימת ברמן — the porous-channel similarity solution

The reduced equation is `f'''' + Re (f'² − f f'')' = 0` with `f(0) = f''(0) = 0`, `f(1) = 1`,
`f'(1) = 0`. We verify, with genuine derivatives (`HasDerivAt`):

* the Stokes solution `f₀ = (3η − η³)/2` and its derivatives;
* the first-order correction `f₁ = (3η³ − 2η − η⁷)/280`, which satisfies
  `f₁'''' = −(f₀'² − f₀ f₀'')'` and the homogeneous boundary conditions;
* the injection limit `f = sin(πη/2)`, for which `f'² − f f''` is the constant `π²/4`.
-/

namespace WikiPhysics.BermanFlow
open WikiPhysics

/-- Monomial derivative: `d/dη (a η^n) = a n η^(n−1)`, written for the powers we need. -/
theorem d_mono (a : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => a * y ^ (n + 1)) (a * ((n + 1 : ℝ) * x ^ n)) x := by
  have h := (hasDerivAt_pow (n + 1) x).const_mul a
  simpa using h

/-! ### The Stokes (Re = 0) solution -/

noncomputable def f0 (y : ℝ) : ℝ := 3 / 2 * y ^ 1 + (-1 / 2) * y ^ 3
noncomputable def f0' (y : ℝ) : ℝ := 3 / 2 * y ^ 0 + (-3 / 2) * y ^ 2
noncomputable def f0'' (y : ℝ) : ℝ := (-3) * y ^ 1
noncomputable def f0''' (_ : ℝ) : ℝ := -3

theorem f0_d1 (x : ℝ) : HasDerivAt f0 (f0' x) x := by
  have h := (d_mono (3 / 2) 0 x).add (d_mono (-1 / 2) 2 x)
  unfold f0 f0'
  convert h using 1; push_cast; ring

theorem f0_d2 (x : ℝ) : HasDerivAt f0' (f0'' x) x := by
  have h1 : HasDerivAt (fun _ : ℝ => (3 / 2 : ℝ) * x ^ 0) 0 x := hasDerivAt_const x _
  have h := (hasDerivAt_const x (3 / 2 * (1 : ℝ))).add (d_mono (-3 / 2) 1 x)
  unfold f0' f0''
  simp only [pow_zero, mul_one] at h ⊢
  convert h using 1; push_cast; ring

theorem f0_d3 (x : ℝ) : HasDerivAt f0'' (f0''' x) x := by
  have h := d_mono (-3) 0 x
  unfold f0'' f0'''
  convert h using 1; push_cast; ring

theorem f0_bc : f0 0 = 0 ∧ f0'' 0 = 0 ∧ f0 1 = 1 ∧ f0' 1 = 0 := by
  unfold f0 f0' f0''
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-- The nonlinear combination for f₀ is `f₀'² − f₀ f₀'' = 9/4 + (3/4) η⁴`. -/
theorem f0_combo (y : ℝ) : f0' y ^ 2 - f0 y * f0'' y = 9 / 4 + 3 / 4 * y ^ 4 := by
  unfold f0 f0' f0''; ring

/-- Its derivative is `3 η³`. -/
theorem f0_combo_deriv (x : ℝ) :
    HasDerivAt (fun y => f0' y ^ 2 - f0 y * f0'' y) (3 * x ^ 3) x := by
  have h := (hasDerivAt_const x (9 / 4 : ℝ)).add (d_mono (3 / 4) 3 x)
  have e : (fun y => f0' y ^ 2 - f0 y * f0'' y) = (fun y => (9 / 4 : ℝ) + 3 / 4 * y ^ (3 + 1)) := by
    funext y; rw [f0_combo]
  rw [e]
  convert h using 1; push_cast; ring

/-! ### First-order correction -/

noncomputable def f1 (y : ℝ) : ℝ := (3 / 280) * y ^ 3 + (-2 / 280) * y ^ 1 + (-1 / 280) * y ^ 7
noncomputable def f1' (y : ℝ) : ℝ := (9 / 280) * y ^ 2 + (-2 / 280) + (-7 / 280) * y ^ 6
noncomputable def f1'' (y : ℝ) : ℝ := (18 / 280) * y ^ 1 + (-42 / 280) * y ^ 5
noncomputable def f1''' (y : ℝ) : ℝ := 18 / 280 + (-210 / 280) * y ^ 4
noncomputable def f1'''' (y : ℝ) : ℝ := (-840 / 280) * y ^ 3

theorem f1_d1 (x : ℝ) : HasDerivAt f1 (f1' x) x := by
  have h := ((d_mono (3 / 280) 2 x).add (d_mono (-2 / 280) 0 x)).add (d_mono (-1 / 280) 6 x)
  unfold f1 f1'
  convert h using 1; push_cast; ring

theorem f1_d2 (x : ℝ) : HasDerivAt f1' (f1'' x) x := by
  have h := ((d_mono (9 / 280) 1 x).add (hasDerivAt_const x (-2 / 280 : ℝ))).add
    (d_mono (-7 / 280) 5 x)
  unfold f1' f1''
  convert h using 1; push_cast; ring

theorem f1_d3 (x : ℝ) : HasDerivAt f1'' (f1''' x) x := by
  have h := (d_mono (18 / 280) 0 x).add (d_mono (-42 / 280) 4 x)
  unfold f1'' f1'''
  convert h using 1; push_cast; ring

theorem f1_d4 (x : ℝ) : HasDerivAt f1''' (f1'''' x) x := by
  have h := (hasDerivAt_const x (18 / 280 : ℝ)).add (d_mono (-210 / 280) 3 x)
  unfold f1''' f1''''
  convert h using 1; push_cast; ring

/-- The O(Re) equation: `f₁'''' = −(f₀'² − f₀ f₀'')' = −3η³`. -/
theorem f1_equation (y : ℝ) : f1'''' y = -(3 * y ^ 3) := by
  unfold f1''''; ring

/-- Homogeneous boundary conditions for the correction. -/
theorem f1_bc : f1 0 = 0 ∧ f1'' 0 = 0 ∧ f1 1 = 0 ∧ f1' 1 = 0 := by
  unfold f1 f1' f1''
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-- Centre-line axial velocity to first order: `f'(0) = 3/2 − Re/140`. -/
theorem centreline : f0' 0 = 3 / 2 ∧ f1' 0 = -1 / 140 := by
  unfold f0' f1'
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
