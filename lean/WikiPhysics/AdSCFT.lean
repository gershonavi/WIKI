import WikiPhysics.Basic

/-!
# התאמת AdS/CFT (AdS/CFT correspondence)

* Dimension counting of the three main examples.
* The rotating relativistic string: `J = E² / (2π T)` (Regge trajectories), and the measured
  slopes of the ρ–a₂–ρ₃–a₄ trajectory.
* The Kovtun–Son–Starinets value `ħ / (4π k_B)` in kelvin-seconds.
* The hyperbolic disk: a point at hyperbolic distance `d` from the centre has Euclidean radius
  `tanh(d/2) < 1`, so the boundary is infinitely far away.
-/

namespace WikiPhysics.AdSCFT
open WikiPhysics

/-- AdS₅ × S⁵ (type IIB, 10 dimensions), AdS₇ × S⁴ and AdS₄ × S⁷ (M-theory, 11 dimensions);
the boundary of AdS_{d+1} has `d` dimensions. -/
theorem dimensions : 5 + 5 = 10 ∧ 7 + 4 = 11 ∧ 4 + 7 = 11 ∧ 5 - 1 = 4 ∧ 7 - 1 = 6 ∧ 4 - 1 = 3 := by
  decide

/-- A string of tension `T`, length `2R`, rotating with its ends at the speed of light, has
energy `E = π R T` and angular momentum `J = π T R² / 2` (units c = 1). Then `J = E² / (2π T)`. -/
theorem rotating_string (R T : ℝ) (hT : T ≠ 0) :
    (Real.pi * R * T) ^ 2 / (2 * Real.pi * T) = Real.pi * T * R ^ 2 / 2 := by
  rw [div_eq_iff (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hT)]
  ring

/-- Slopes of the leading meson Regge trajectory, ΔJ / Δ(M²) in GeV⁻², with PDG masses
ρ(770) = 0.7753, a₂(1320) = 1.3182, ρ₃(1690) = 1.6888, a₄(1970) = 1.967 GeV:
all between 0.85 and 1.0 GeV⁻². -/
theorem regge_slopes :
    (0.85 : ℝ) < 1 / (1.3182 ^ 2 - 0.7753 ^ 2) ∧ 1 / (1.3182 ^ 2 - 0.7753 ^ 2) < (1.0 : ℝ) ∧
    (0.85 : ℝ) < 1 / (1.6888 ^ 2 - 1.3182 ^ 2) ∧ 1 / (1.6888 ^ 2 - 1.3182 ^ 2) < (1.0 : ℝ) ∧
    (0.85 : ℝ) < 1 / (1.967 ^ 2 - 1.6888 ^ 2) ∧ 1 / (1.967 ^ 2 - 1.6888 ^ 2) < (1.0 : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-- KSS bound `η/s = ħ/(4π k_B) = h/(8π² k_B) ≈ 6.08 × 10⁻¹³ K·s`. -/
theorem kss_value : 6.07e-13 < h / (8 * Real.pi ^ 2 * kB) ∧
    h / (8 * Real.pi ^ 2 * kB) < 6.09e-13 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have q1 : (3.1415 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith
  have q2 : Real.pi ^ 2 < (3.1416 : ℝ) ^ 2 := by nlinarith
  have hden : 0 < 8 * Real.pi ^ 2 * kB := by unfold kB; positivity
  unfold h
  constructor
  · rw [lt_div_iff₀ hden]; unfold kB; nlinarith
  · rw [div_lt_iff₀ hden]; unfold kB; nlinarith

/-- Poincaré disk: the Euclidean radius of a point at hyperbolic distance `d` is
`tanh(d/2) = (e^d − 1)/(e^d + 1)` (invert `d = ln((1+r)/(1−r))`), which is always less than 1 —
no finite distance reaches the boundary circle. -/
theorem disk_radius_lt_one (d : ℝ) : (Real.exp d - 1) / (Real.exp d + 1) < 1 := by
  have h := Real.exp_pos d
  rw [div_lt_one (by linarith)]
  linarith

/-- And the inversion is exact: with `r = (e^d − 1)/(e^d + 1)`, `(1 + r)/(1 − r) = e^d`. -/
theorem disk_inversion (d : ℝ) :
    (1 + (Real.exp d - 1) / (Real.exp d + 1)) / (1 - (Real.exp d - 1) / (Real.exp d + 1)) =
      Real.exp d := by
  have h := Real.exp_pos d
  have h1 : Real.exp d + 1 ≠ 0 := by linarith
  have e1 : 1 + (Real.exp d - 1) / (Real.exp d + 1) = 2 * Real.exp d / (Real.exp d + 1) := by
    rw [eq_div_iff h1, add_mul, div_mul_cancel₀ _ h1]; ring
  have e2 : 1 - (Real.exp d - 1) / (Real.exp d + 1) = 2 / (Real.exp d + 1) := by
    rw [eq_div_iff h1, sub_mul, div_mul_cancel₀ _ h1]; ring
  rw [e1, e2, div_div_div_cancel_right₀ h1]
  field_simp

/-- 't Hooft coupling and the AdS radius: `λ = g² N`, and `R⁴/ℓ_s⁴ = λ`; doubling N at fixed
`g²` doubles `λ`, so `R/ℓ_s` grows by `2^{1/4}`. -/
theorem thooft_double (g2 N : ℝ) : g2 * (2 * N) = 2 * (g2 * N) := by ring

end WikiPhysics.AdSCFT
