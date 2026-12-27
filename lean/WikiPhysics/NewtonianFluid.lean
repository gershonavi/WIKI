import WikiPhysics.Basic

/-!
# Newtonian fluid — זורם ניוטוני

* `profile`: u = ΔP (R² − r²)/(4ηℓ) satisfies −η u′ = r ΔP/(2ℓ) and vanishes at the wall;
  `flow_rate`: ∫₀ᴿ 2πr u dr = πR⁴ΔP/(8ηℓ); `half_radius`: factor 16.
* `deviatoric_traceless`: the shear part of the Newtonian stress has zero trace; `dissipation`: τγ̇ = ηγ̇² ≥ 0.
* `stokes_velocity`: force balance of a sinking sphere; worked numbers `couette`, `pipe_example`, `sphere_example`, `paint`.

**Experimental axiom**: the viscosity of air at 100 °C, 21.8 ± 0.3 µPa·s (handbook value; the bar is OURS).
`sutherland_within_error_bar`: Sutherland's formula from 18.2 µPa·s at 20 °C with S = 110.4 K falls in the bar (stated through squares, to
avoid the 3/2 power). `hard_spheres_excluded`: the √T law does not. S is an empirical constant fitted to air.

**Not checked:** the classification of isotropic tensors, Stokes' drag formula, the kinetic-theory estimate.
-/

namespace WikiPhysics.NewtonianFluid

noncomputable section

theorem profile (D η l R r : ℝ) (hη : η ≠ 0) (hl : l ≠ 0) :
    HasDerivAt (fun s => D / (4 * η * l) * (R ^ 2 - s ^ 2)) (-(r * D / (2 * l)) / η) r ∧
      D / (4 * η * l) * (R ^ 2 - R ^ 2) = 0 := by
  constructor
  · have h := ((hasDerivAt_pow 2 r).const_sub (R ^ 2)).const_mul (D / (4 * η * l))
    convert h using 1
    push_cast
    first | (field_simp; ring) | field_simp
  · ring

theorem flow_rate (D η l R : ℝ) (hη : η ≠ 0) (hl : l ≠ 0) :
    ∫ r in (0 : ℝ)..R, 2 * Real.pi * r * (D / (4 * η * l) * (R ^ 2 - r ^ 2)) = Real.pi * R ^ 4 * D / (8 * η * l) := by
  have key : ∀ x ∈ Set.uIcc (0 : ℝ) R, HasDerivAt
      (fun r => 2 * Real.pi * (D / (4 * η * l)) * (R ^ 2 * (r ^ 2 / 2) - r ^ 4 / 4))
      (2 * Real.pi * x * (D / (4 * η * l) * (R ^ 2 - x ^ 2))) x := by
    intro x _
    have h1 := (((hasDerivAt_pow 2 x).div_const 2).const_mul (R ^ 2)).sub ((hasDerivAt_pow 4 x).div_const 4)
    have h2 := h1.const_mul (2 * Real.pi * (D / (4 * η * l)))
    convert h2 using 1
    push_cast; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt key (by apply Continuous.intervalIntegrable; fun_prop)]
  first | (field_simp; ring) | field_simp

theorem half_radius (R : ℝ) : (R / 2) ^ 4 = R ^ 4 / 16 := by ring

theorem deviatoric_traceless (η a b c : ℝ) :
    η * (2 * a - 2 / 3 * (a + b + c)) + η * (2 * b - 2 / 3 * (a + b + c)) + η * (2 * c - 2 / 3 * (a + b + c)) = 0 := by ring

theorem dissipation (η g : ℝ) (h : 0 ≤ η) : η * g * g = η * g ^ 2 ∧ 0 ≤ η * g ^ 2 := ⟨by ring, by positivity⟩

theorem stokes_velocity (η r v d g : ℝ) (hη : η ≠ 0) (hr : r ≠ 0)
    (h : 6 * Real.pi * η * r * v = 4 / 3 * Real.pi * r ^ 3 * d * g) : v = 2 * d * g * r ^ 2 / (9 * η) := by
  have hp := Real.pi_ne_zero
  rw [eq_div_iff (by positivity)]
  have h2 : Real.pi * r * (v * (9 * η) - 2 * d * g * r ^ 2) = 0 := by linear_combination 3 / 2 * h
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact absurd h3 (mul_ne_zero hp hr)
  · linarith

theorem couette : (0.1 : ℝ) / 0.001 = 100 ∧ (1e-3 : ℝ) * 100 = 0.1 ∧ (1.4 * 100 * 0.1 : ℝ) = 14 := by norm_num

theorem pipe_example : (1000 * 0.001 ^ 2 / (4 * 1e-3 * 1) : ℝ) = 0.25 ∧ (0.125 * 0.002 / 1e-6 : ℝ) = 250 := by norm_num

theorem sphere_example : |2 * 6589 * 9.81 * 1e-6 / (9 * 1.41) - (0.0102 : ℝ)| < 0.0001 := by
  rw [abs_lt]; constructor <;> norm_num

theorem paint : (5 / Real.sqrt 100 : ℝ) = 0.5 := by
  rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num

axiom eta_air100 : ℝ
/-- µPa·s at 100 °C (handbook value, our bar) -/
axiom eta_air100_bar : (pm 21.8 0.3).mem eta_air100

/-- square of Sutherland's prediction: (T/T₀)³ under the square -/
theorem sutherland_within_error_bar :
    (21.8 - 0.3 : ℝ) ^ 2 ≤ (18.2 * ((293.15 + 110.4) / (373.15 + 110.4))) ^ 2 * (373.15 / 293.15) ^ 3 ∧
    (18.2 * ((293.15 + 110.4) / (373.15 + 110.4))) ^ 2 * (373.15 / 293.15) ^ 3 ≤ (21.8 + 0.3 : ℝ) ^ 2 := by
  constructor <;> norm_num

theorem hard_spheres_excluded : 18.2 * Real.sqrt (373.15 / 293.15) < eta_air100 := by
  obtain ⟨a, _⟩ := eta_air100_bar
  have h : Real.sqrt (373.15 / 293.15) < 1.13 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h2 : (18.2 * 1.13 : ℝ) < 21.8 - 0.3 := by norm_num
  have h3 : (21.8 - 0.3 : ℝ) ≤ eta_air100 := a
  linarith

end

end WikiPhysics.NewtonianFluid
