import WikiPhysics.Basic

/-!
# Reynolds transport theorem — worked numbers
-/

namespace WikiPhysics.ReynoldsTransport

/-- 1D check, f(x,t) = x t on [t, 2t]: the integral is (3/2) t³, so its derivative is (9/2) t².
Leibniz: ∫ ∂f/∂t = (3/2) t², boundary terms 2·f(2t,t) - 1·f(t,t) = 4t² - t². -/
theorem leibniz_1d (t : ℝ) : (3 / 2 * t ^ 2) + (2 * (2 * t * t) - 1 * (t * t)) = 9 / 2 * t ^ 2 := by ring

/-- The integral itself: ∫_t^{2t} x t dx = t · ((2t)² - t²)/2 = (3/2) t³. -/
theorem leibniz_integral (t : ℝ) : t * (((2 * t) ^ 2 - t ^ 2) / 2) = 3 / 2 * t ^ 3 := by ring

/-- Uniform expansion v = α x in 3D: div v = 3α. Hubble flow with H₀ = 67.4 km/s/Mpc:
3H₀ ∈ (6.55e-18, 6.56e-18) s⁻¹. -/
theorem hubble_divergence : (6.55e-18 : ℝ) < 3 * (67.4e3 / 3.0857e22) ∧ 3 * (67.4e3 / 3.0857e22) < (6.56e-18 : ℝ) := by
  constructor <;> norm_num

/-- Draining a tank (A = 1 m², hole of 1 cm diameter, h₀ = 1 m): the ideal time is (A/a)√(2h₀/g);
√(2/9.81) ∈ (0.4515, 0.4516). -/
theorem sqrt_bounds : (0.4515 : ℝ) < Real.sqrt (2 / 9.81) ∧ Real.sqrt (2 / 9.81) < 0.4516 := by
  constructor
  · exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  · exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

/-- Rocket check (no logarithms): with exhaust speed 3000 m/s, a small burn Δm = 1% of the mass
gives Δv ≈ 3000 × 0.01 = 30 m/s, the first-order term of u ln(m₀/m₁). -/
theorem rocket_small_burn : (3000 : ℝ) * 0.01 = 30 := by norm_num

/-- Measured discharge coefficient of a sharp-edged orifice (vena contracta). -/
axiom Cd : ℝ
axiom Cd_measured : (pm 0.61 0.01).mem Cd

/-- Kirchhoff's free-streamline contraction coefficient π/(π+2) lies inside the band. -/
theorem kirchhoff_within_error_bar : (pm 0.61 0.01).mem (Real.pi / (Real.pi + 2)) := by
  have h1 := Real.pi_gt_d2
  have h2 := Real.pi_lt_d2
  constructor
  · show (0.61 : ℝ) - 0.01 ≤ Real.pi / (Real.pi + 2)
    rw [le_div_iff₀ (by linarith)]; nlinarith
  · show Real.pi / (Real.pi + 2) ≤ (0.61 : ℝ) + 0.01
    rw [div_le_iff₀ (by linarith)]; nlinarith

/-- The naive "the jet fills the whole hole" (C = 1) is excluded. -/
theorem ideal_excluded : ¬ (pm 0.61 0.01).mem 1 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

/-- Borda's re-entrant mouthpiece value 1/2 does not describe a sharp-edged orifice. -/
theorem borda_excluded : ¬ (pm 0.61 0.01).mem (1 / 2) := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

end WikiPhysics.ReynoldsTransport
