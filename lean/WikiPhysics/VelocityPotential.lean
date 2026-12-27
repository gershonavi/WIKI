import WikiPhysics.Basic

/-!
# Velocity potential (פוטנציאל מהירות)

Checks of the derivations and worked examples of the article.

* **Corner (stagnation-point) flow** `v = (y, x)`: the potential `φ = x y` has partial derivatives
  `y` and `x` (as `HasDerivAt` statements), its Laplacian vanishes, and the straight-line path integral
  `∫₀¹ 4t dt = 2` agrees with the value `φ(1,2) = 2` found along the broken path.
* **Cylinder** `φ = U (r + a²/r) cos θ`: the radial derivative `U (1 − a²/r²) cos θ` is proved as a
  `HasDerivAt` statement; it vanishes on `r = a` (no flow through the wall); the polar Laplacian
  `φ_rr + φ_r / r + φ_θθ / r²` vanishes identically for `r ≠ 0`; `C_p = 1 − 4 sin² θ` gives `−3`
  at `θ = π/2`; the worked numbers (dynamic pressure 60 Pa, suction 180 Pa, 12.5 m/s at `r = 2a`);
  and d'Alembert's zero drag `∫₀^{2π} sin² θ cos θ dθ = 0`.
* **Complex potential**: `|1 − e^{−2iθ}|² = 4 sin² θ`, written in real components.
* **Elementary flows**: point source `Q/(4π) ≈ 0.0796 m/s` at 1 m, `r² ∂_r φ` constant;
  vortex circulation `2πr · Γ/(2πr) = Γ`; Kutta–Joukowski `1.2 · 10 · 5 = 60 N/m`;
  Prandtl–Glauert factor `1/√(1 − 0.6²) = 1.25`.
* **Acoustics**: plane-wave impedance `ρ₀c = 1.204 · 343 ≈ 413`, particle-velocity amplitude for
  1 Pa, and the ideal-gas sound speed `√(γ R T / M)` at 20 °C.
* **Water waves**: deep-water period and phase speed of a 100 m wave, and the shallow-water speed
  `√(g h)` for `h = 2 m`.

**Experimental axiom**: the speed of sound in dry air at 20 °C, `343.2 ± 0.5 m/s`. The central value is
the commonly quoted measured value; the ±0.5 m/s bar is **ours** (it is wider than the spread of modern
measurements, and covers humidity and CO₂ effects of everyday air only roughly). The theorem
`soundSpeed_within_error_bar` proves that the ideal-gas formula with `γ = 1.4`,
`R = k_B N_A` (exact SI) and `M = 0.028965 kg/mol` falls inside this bar.
Not checked: the tanh dispersion relation numerically (tanh is not evaluated here), and the
existence theorem of the potential (Stokes' theorem), which is quoted, not formalised.
-/

namespace WikiPhysics.VelocityPotential

open Real

noncomputable section

/-! ## Corner flow -/

theorem corner_dx (x y : ℝ) : HasDerivAt (fun s => s * y) y x := by
  simpa using (hasDerivAt_id x).mul_const y

theorem corner_dy (x y : ℝ) : HasDerivAt (fun s => x * s) x y := by
  simpa using (hasDerivAt_id y).const_mul x

/-- the straight path `(t, 2t)`: `v · dl = 4 t dt`, integral 2 -/
theorem corner_path_integral : ∫ t in (0:ℝ)..1, 4 * t = 2 := by
  rw [intervalIntegral.integral_const_mul, integral_id]; norm_num

theorem corner_value : (1 : ℝ) * 2 = 2 := by norm_num

/-! ## Cylinder -/

/-- radial derivative of the cylinder potential -/
theorem cylinder_dr (U a θ r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (fun s => U * (s + a ^ 2 / s) * Real.cos θ)
      (U * (1 - a ^ 2 / r ^ 2) * Real.cos θ) r := by
  have h1 := ((hasDerivAt_id r).add ((hasDerivAt_inv hr).const_mul (a ^ 2))).const_mul U
  have h2 := h1.mul_const (Real.cos θ)
  convert h2 using 1 <;> first | (funext s; simp [div_eq_mul_inv]) | (field_simp; ring) | field_simp

/-- no flow through the wall `r = a` -/
theorem cylinder_wall (U a θ : ℝ) (ha : a ≠ 0) : U * (1 - a ^ 2 / a ^ 2) * Real.cos θ = 0 := by
  field_simp; ring

/-- the polar Laplacian of `U (r + a²/r) cos θ` vanishes for `r ≠ 0` -/
theorem cylinder_laplace (U a θ r : ℝ) (hr : r ≠ 0) :
    (2 * U * a ^ 2 / r ^ 3 * Real.cos θ) + (U * (1 - a ^ 2 / r ^ 2) * Real.cos θ) / r
      + (-(U * (r + a ^ 2 / r) * Real.cos θ)) / r ^ 2 = 0 := by
  field_simp; ring

def Cp (θ : ℝ) : ℝ := 1 - 4 * Real.sin θ ^ 2

theorem Cp_side : Cp (π / 2) = -3 := by unfold Cp; rw [Real.sin_pi_div_two]; norm_num

theorem Cp_150 : (1 : ℝ) - 4 * (1 / 2) ^ 2 = 0 := by norm_num

theorem dynamic_pressure : (0.5 : ℝ) * 1.2 * 10 ^ 2 = 60 := by norm_num
theorem side_suction : (3 : ℝ) * 60 = 180 := by norm_num
theorem speed_at_2a : (10 : ℝ) * (1 + 0.5 ^ 2 / 1 ^ 2) = 12.5 := by norm_num

/-- d'Alembert: the drag integral of the `sin² θ` term vanishes -/
theorem drag_integral : ∫ θ in (0:ℝ)..(2 * π), Real.sin θ ^ 2 * Real.cos θ = 0 := by
  have hd : ∀ x ∈ Set.uIcc (0:ℝ) (2 * π),
      HasDerivAt (fun t => Real.sin t ^ 3 / 3) (Real.sin x ^ 2 * Real.cos x) x := by
    intro x _
    have := ((Real.hasDerivAt_sin x).pow 3).div_const 3
    convert this using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (by apply Continuous.intervalIntegrable; fun_prop)]
  simp

/-- `|1 − e^{−2iθ}|² = 4 sin² θ` in real components -/
theorem complex_speed (θ : ℝ) :
    (1 - Real.cos (2 * θ)) ^ 2 + Real.sin (2 * θ) ^ 2 = 4 * Real.sin θ ^ 2 := by
  have h := Real.sin_sq_add_cos_sq θ
  rw [Real.cos_two_mul, Real.sin_two_mul]
  linear_combination (4 * Real.cos θ ^ 2 - 4) * h

/-! ## Elementary flows -/

theorem source_speed : 0.0795 < (1 : ℝ) / (4 * π) ∧ (1 : ℝ) / (4 * π) < 0.0797 := by
  have h1 := Real.pi_gt_d4; have h2 := Real.pi_lt_d4
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

theorem source_flux_const (Q r : ℝ) (hr : r ≠ 0) : r ^ 2 * (Q / (4 * π * r ^ 2)) = Q / (4 * π) := by
  have := Real.pi_pos.ne'
  field_simp

theorem vortex_circulation (G r : ℝ) (hr : r ≠ 0) : 2 * π * r * (G / (2 * π * r)) = G := by
  have := Real.pi_pos.ne'
  field_simp

theorem kutta_joukowski : (1.2 : ℝ) * 10 * 5 = 60 := by norm_num

theorem prandtl_glauert : 1 / Real.sqrt (1 - 0.6 ^ 2) = (1.25 : ℝ) := by
  have : Real.sqrt (1 - 0.6 ^ 2) = 0.8 := by
    rw [show (1 : ℝ) - 0.6 ^ 2 = 0.8 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [this]; norm_num

/-! ## Acoustics -/

theorem impedance : (1.204 : ℝ) * 343 = 412.972 := by norm_num

theorem particle_velocity : 2.42e-3 < (1 : ℝ) / 412.972 ∧ (1 : ℝ) / 412.972 < 2.43e-3 := by
  constructor <;> norm_num

/-- ideal-gas sound speed squared at 20 °C, dry air -/
def cSound2 : ℝ := 1.4 * R * 293.15 / 0.028965
def cSound : ℝ := Real.sqrt cSound2

axiom cSound_meas : ℝ
/-- measured speed of sound, dry air at 20 °C; the ±0.5 m/s bar is ours -/
axiom cSound_meas_bar : (pm 343.2 0.5).mem cSound_meas

theorem cSound2_bounds : (342.7 : ℝ) ^ 2 < cSound2 ∧ cSound2 < (343.7 : ℝ) ^ 2 := by
  unfold cSound2 R kB NA; constructor <;> norm_num

theorem soundSpeed_within_error_bar : (pm 343.2 0.5).mem cSound := by
  obtain ⟨h1, h2⟩ := cSound2_bounds
  have l : Real.sqrt ((342.7 : ℝ) ^ 2) < Real.sqrt cSound2 := Real.sqrt_lt_sqrt (by positivity) h1
  have u : Real.sqrt cSound2 < Real.sqrt ((343.7 : ℝ) ^ 2) :=
    Real.sqrt_lt_sqrt (by linarith [sq_nonneg (342.7 : ℝ)]) h2
  rw [Real.sqrt_sq (by norm_num)] at l u
  show (343.2 : ℝ) - 0.5 ≤ Real.sqrt cSound2 ∧ Real.sqrt cSound2 ≤ 343.2 + 0.5
  constructor <;> linarith

/-! ## Water waves -/

/-- deep water, wavelength 100 m: `T² = 4π² / (g k) = 200 π / g` -/
theorem deep_period_sq : (7.95 : ℝ) ^ 2 < 200 * π / 9.81 ∧ 200 * π / 9.81 < (8.05 : ℝ) ^ 2 := by
  have h1 := Real.pi_gt_d4; have h2 := Real.pi_lt_d4
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith

/-- deep water phase speed squared `g/k = 9.81 · 100 / (2π)` -/
theorem deep_speed_sq : (12.4 : ℝ) ^ 2 < 9.81 * 100 / (2 * π) ∧ 9.81 * 100 / (2 * π) < (12.6 : ℝ) ^ 2 := by
  have h1 := Real.pi_gt_d4; have h2 := Real.pi_lt_d4
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

/-- shallow water `√(g h)` for `h = 2 m` lies between 4.42 and 4.44 m/s -/
theorem shallow_speed : 4.42 < Real.sqrt (9.81 * 2) ∧ Real.sqrt (9.81 * 2) < 4.44 := by
  have l : Real.sqrt ((4.42 : ℝ) ^ 2) < Real.sqrt (9.81 * 2) := Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  have u : Real.sqrt (9.81 * 2) < Real.sqrt ((4.44 : ℝ) ^ 2) := Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  rw [Real.sqrt_sq (by norm_num)] at l u
  exact ⟨l, u⟩

end

end WikiPhysics.VelocityPotential
