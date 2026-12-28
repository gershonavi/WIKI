import WikiPhysics.Basic

/-!
# Shock wave — גל הלם

* `traffic`: the edge of a jam moves at −180/13 km/h.
* `prandtl`: mass, momentum and energy conservation with u₁ ≠ u₂ give u₁ u₂ (γ+1) = 2 (γ−1) H.
* `density_ratio`, `pressure_ratio`: the Rankine–Hugoniot ratios from the Prandtl relation and the momentum equation.
* `density_limit`: the density ratio stays below (γ+1)/(γ−1).
* `mach_two`, `entropy_mach_two` (Δs > 0 written without logarithms), `steepening`, `mach_cone`.

**Experimental axioms (published bars), Abell 2146 bow shock, Russell et al. 2012:** density jump 2.5 ± 0.2, Mach number 2.3 ± 0.2, temperature jump 1.8 ± 0.3.
* `mach_within_error_bar`: M from the central density jump lies inside 2.3 ± 0.2.
* `temperature_two_sigma`: the predicted temperature jump 2.4 is outside one and inside (at the edge of) two standard deviations.
-/

namespace WikiPhysics.ShockWaveBasics

noncomputable section

axiom densityJump : ℝ
axiom densityJump_bar : (pm 2.5 0.2).mem densityJump
axiom machA2146 : ℝ
axiom machA2146_bar : (pm 2.3 0.2).mem machA2146
axiom tempJump : ℝ
axiom tempJump_bar : (pm 1.8 0.3).mem tempJump

theorem traffic (s : ℝ) (h : 20 * (90 - s) = 150 * (0 - s)) : s = -(180 / 13) := by linarith

/-- g = γ; p/ρ is eliminated with the energy equation g p/((g−1) ρ) + u²/2 = H -/
theorem prandtl (g r1 r2 p1 p2 u1 u2 H : ℝ) (hu1 : u1 ≠ 0) (hu2 : u2 ≠ 0) (hr1 : r1 ≠ 0) (hne : u1 ≠ u2)
    (mass : r1 * u1 = r2 * u2) (mom : p1 + r1 * u1 ^ 2 = p2 + r2 * u2 ^ 2)
    (en1 : g * p1 = (g - 1) * r1 * (H - u1 ^ 2 / 2)) (en2 : g * p2 = (g - 1) * r2 * (H - u2 ^ 2 / 2)) :
    (g + 1) * (u1 * u2) = 2 * (g - 1) * H := by
  have h1 : (g - 1) * r1 * (H - u1 ^ 2 / 2) + g * r1 * u1 ^ 2 = (g - 1) * r2 * (H - u2 ^ 2 / 2) + g * r2 * u2 ^ 2 := by
    linear_combination g * mom - en1 + en2
  have h2 : (r1 * (u1 - u2)) * ((g + 1) * (u1 * u2) - 2 * (g - 1) * H) = 0 := by
    linear_combination 2 * u2 * h1 - (2 * (g - 1) * (H - u2 ^ 2 / 2) + 2 * g * u2 ^ 2) * mass
  rcases mul_eq_zero.mp h2 with h3 | h3
  · rcases mul_eq_zero.mp h3 with h4 | h4
    · exact absurd h4 hr1
    · exact absurd (sub_eq_zero.mp h4) hne
  · linarith

/-- with H = c²/(γ−1) + u₁²/2 and M = u₁/c: u₁/u₂ = (γ+1)M²/((γ−1)M²+2) -/
theorem density_ratio (g c M u2 : ℝ) (hc : 0 < c) (hM : 0 < M) (hu : 0 < u2) (hg : 1 < g)
    (hP : (g + 1) * ((M * c) * u2) = 2 * c ^ 2 + (g - 1) * (M * c) ^ 2) :
    (M * c) / u2 = (g + 1) * M ^ 2 / ((g - 1) * M ^ 2 + 2) := by
  have hd : 0 < (g - 1) * M ^ 2 + 2 := by
    have := mul_pos (sub_pos.mpr hg) (pow_pos hM 2)
    linarith
  rw [div_eq_div_iff hu.ne' hd.ne']
  have h1 : c * ((g + 1) * M * u2 - c * (2 + (g - 1) * M ^ 2)) = 0 := by linear_combination hP
  rcases mul_eq_zero.mp h1 with h2 | h2
  · exact absurd h2 hc.ne'
  · linear_combination -M * h2

/-- p₂/p₁ = 1 + γM²(1 − u₂/u₁), with u₂/u₁ from the previous theorem -/
theorem pressure_ratio (g M : ℝ) (hM : M ≠ 0) (hg : g + 1 ≠ 0) :
    1 + g * M ^ 2 * (1 - ((g - 1) * M ^ 2 + 2) / ((g + 1) * M ^ 2)) = 1 + 2 * g / (g + 1) * (M ^ 2 - 1) := by
  field_simp
  ring

theorem density_limit (g M : ℝ) (hg : 1 < g) (hM : 0 < M) : (g + 1) * M ^ 2 / ((g - 1) * M ^ 2 + 2) < (g + 1) / (g - 1) := by
  have h1 : 0 < g - 1 := sub_pos.mpr hg
  have h2 : 0 < (g - 1) * M ^ 2 := mul_pos h1 (pow_pos hM 2)
  rw [div_lt_div_iff₀ (by linarith) h1]
  nlinarith

theorem mach_two : ((2.4 : ℝ) * 2 ^ 2) / (0.4 * 2 ^ 2 + 2) = 8 / 3 ∧ (1 : ℝ) + 2.8 / 2.4 * (2 ^ 2 - 1) = 4.5 ∧ (4.5 : ℝ) / (8 / 3) = 1.6875 ∧ (680 : ℝ) / (8 / 3) = 255 := by norm_num

theorem prandtl_check : (680 : ℝ) * 255 = 0.8 / 2.4 * (340 ^ 2 / 0.4 + 680 ^ 2 / 2) := by norm_num

/-- Δs > 0 at M = 2, i.e. p₂/p₁ > (ρ₂/ρ₁)^1.4, raised to the fifth power: 4.5⁵ > (8/3)⁷ -/
theorem entropy_mach_two : ((8 : ℝ) / 3) ^ 7 < 4.5 ^ 5 := by norm_num

/-- metres until a 1 kHz, 140 dB tone becomes vertical (π between 3.1415 and 3.1416) -/
theorem steepening : (22 : ℝ) < 343 * (0.343 / (3.1416 * 2.4 * 0.69)) ∧ (343 : ℝ) * (0.343 / (3.1415 * 2.4 * 0.69)) < 23 := by constructor <;> norm_num

theorem mach_cone : Real.sin (Real.pi / 6) = 1 / 2 := Real.sin_pi_div_six

/-- γ = 5/3: ratio r gives M² = 3r/(4 − r) -/
theorem mach_from_density (r M2 : ℝ) (h4 : r ≠ 4) (hd : M2 + 3 ≠ 0) (h : r = 4 * M2 / (M2 + 3)) : M2 = 3 * r / (4 - r) := by
  have h1 : r * (M2 + 3) = 4 * M2 := by rw [h]; field_simp
  rw [eq_div_iff (sub_ne_zero.mpr (Ne.symm h4))]
  linear_combination -h1

theorem a2146_mach_squared : 3 * (2.5 : ℝ) / (4 - 2.5) = 5 := by norm_num

theorem mach_within_error_bar : (pm 2.3 0.2).mem (Real.sqrt 5) := by
  dsimp only [Bar.mem, pm]
  constructor
  · apply Real.le_sqrt_of_sq_le; norm_num
  · rw [Real.sqrt_le_left (by norm_num)]; norm_num

def tempPrediction : ℝ := (5 * 5 - 1) * (5 + 3) / (16 * 5)

theorem temperature_two_sigma : tempPrediction = 2.4 ∧ 1.8 + 0.3 < tempPrediction ∧ tempPrediction ≤ 1.8 + 2 * 0.3 := by
  unfold tempPrediction; norm_num

theorem temperature_difference : 0.3 ≤ tempPrediction - tempJump := by
  obtain ⟨a, b⟩ := tempJump_bar
  dsimp only [pm] at a b
  unfold tempPrediction; linarith

end

end WikiPhysics.ShockWaveBasics
