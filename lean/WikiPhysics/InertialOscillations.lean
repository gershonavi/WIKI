import Mathlib

/-!
# Inertial oscillations

No experimental axiom. Checked: the f-plane solution `u = V cos ft, v = -V sin ft`
of `du/dt = f v, dv/dt = -f u` (with derivatives), the Coriolis parameter and the
inertial period at 45° (Ω = 7.2921e-5 s⁻¹), and the bound ω ≤ 2Ω for inertial waves.
-/

namespace WikiPhysics.InertialOscillations

open Real

theorem u_eq (V f t : ℝ) :
    HasDerivAt (fun t => V * Real.cos (f * t)) (f * (-(V * Real.sin (f * t)))) t := by
  have h1 : HasDerivAt (fun t => f * t) f t := by simpa using (hasDerivAt_id t).const_mul f
  have := (h1.cos).const_mul V
  convert this using 1
  ring

theorem v_eq (V f t : ℝ) :
    HasDerivAt (fun t => -(V * Real.sin (f * t))) (-f * (V * Real.cos (f * t))) t := by
  have h1 : HasDerivAt (fun t => f * t) f t := by simpa using (hasDerivAt_id t).const_mul f
  have := ((h1.sin).const_mul V).neg
  convert this using 1
  ring

/-- Speed is conserved: `u² + v² = V²`. -/
theorem speed_const (V f t : ℝ) : (V * Real.cos (f * t)) ^ 2 + (-(V * Real.sin (f * t))) ^ 2 = V ^ 2 := by
  have := Real.sin_sq_add_cos_sq (f * t)
  nlinarith [this]

/-- Coriolis parameter at 45°: `2Ω sin(π/4) = Ω √2 ∈ (1.0312, 1.0313) × 10⁻⁴ s⁻¹`. -/
theorem coriolis45 : (1.0312e-4:ℝ) < 2 * 7.2921e-5 * Real.sin (π / 4) ∧
    2 * 7.2921e-5 * Real.sin (π / 4) < 1.0313e-4 := by
  rw [Real.sin_pi_div_four]
  have h1 : (1.41421:ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : Real.sqrt 2 < 1.41422 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> nlinarith

/-- Inertial period `2π/f` with f ∈ (1.0312, 1.0313)·10⁻⁴: between 60 900 and 60 940 s (≈ 16.9 h). -/
theorem period45 (f : ℝ) (h1 : 1.0312e-4 < f) (h2 : f < 1.0313e-4) :
    60900 < 2 * π / f ∧ 2 * π / f < 60940 := by
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  have hf : 0 < f := by linarith
  constructor
  · rw [lt_div_iff₀ hf]; nlinarith
  · rw [div_lt_iff₀ hf]; nlinarith

/-- Inertial waves: `ω = 2Ω cos θ` never exceeds `2Ω`. -/
theorem inertial_wave_bound (Ω θ : ℝ) (hΩ : 0 ≤ Ω) : 2 * Ω * Real.cos θ ≤ 2 * Ω := by
  have := Real.cos_le_one θ
  nlinarith

end WikiPhysics.InertialOscillations
