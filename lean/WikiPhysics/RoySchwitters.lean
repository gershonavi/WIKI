import WikiPhysics.Basic

/-!
# Roy Schwitters — quarks have spin ½

* Experimental axiom: jet-axis polar distribution at √s = 7.4 GeV (SPEAR, SLAC-LBL detector),
  1 + α cos²θ with α = 0.78 ± 0.12 (G. Hanson et al., Phys. Rev. Lett. 35, 1609 (1975)).
  We use a 2σ bar, ± 0.24: the measured jet axis is smeared relative to the quark direction,
  which pulls α below its true value. This is stated in the article.
* Theory: spin-½ quark pairs give α = 1 (sum of |d¹₁₁|² + |d¹₁,₋₁|²) — inside the 2σ bar.
* Excluded: spin-0 pairs (α = −1) and isotropic production (α = 0).
* Worked numbers: σ(μμ) = 4πα²/(3s) ≈ 86.85 nb/s, R = 10/3, the acceptance fraction 0.504,
  the Sokolov–Ternov limit 8/(5√3), and the SSC bending radius.
-/

namespace WikiPhysics.RoySchwitters

axiom alpha : ℝ
axiom alpha_measured : (pm 0.78 0.24).mem alpha

/-- Wigner d-functions for the J = 1 photon: d¹₁₁ = (1+c)/2, d¹₁,₋₁ = (1−c)/2.
The sum of squares is (1 + c²)/2 — i.e. α = 1. -/
theorem spin_half_distribution (c : ℝ) :
    ((1 + c) / 2) ^ 2 + ((1 - c) / 2) ^ 2 = (1 + 1 * c ^ 2) / 2 := by ring

def alpha_spin_half : ℝ := 1

theorem spin_half_within_error_bar : (pm 0.78 0.24).mem alpha_spin_half := by
  constructor <;> norm_num [alpha_spin_half]

theorem spin_zero_excluded : ¬ (pm 0.78 0.24).mem (-1) := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem isotropic_excluded : ¬ (pm 0.78 0.24).mem 0 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

/-- R = N_c Σ Q² for u, d, s, c with three colours. -/
theorem R_ratio : (3 : ℝ) * ((2/3)^2 + (1/3)^2 + (1/3)^2 + (2/3)^2) = 10 / 3 := by norm_num

/-- Acceptance |cos θ| < 0.6 for 1 + cos²θ: (0.6 + 0.6³/3)/(4/3) = 0.504. -/
theorem acceptance : ((0.6 : ℝ) + 0.6 ^ 3 / 3) / (4 / 3) = 0.504 := by norm_num

/-- σ(μμ)·s = 4π · 0.3893794 mb GeV² / (3 · 137.035999²), in nb GeV²: between 86.8 and 86.9. -/
theorem mumu_cross_section :
    (86.8 : ℝ) < 4 * Real.pi * 0.3893794e6 / (3 * 137.035999 ^ 2) ∧
    4 * Real.pi * 0.3893794e6 / (3 * 137.035999 ^ 2) < (86.9 : ℝ) := by
  have p1 := Real.pi_gt_d6; have p2 := Real.pi_lt_d6
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith

/-- Sokolov–Ternov: P_max² = (8/(5√3))² = 64/75. -/
theorem sokolov_ternov_sq : (8 / (5 * Real.sqrt 3)) ^ 2 = 64 / 75 := by
  have h : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpos : Real.sqrt 3 ≠ 0 := by positivity
  rw [div_pow, mul_pow, h]; norm_num

/-- Azimuthal asymmetry at θ = 90° with P² = 0.46: (1 + 0.46)/(1 − 0.46) ∈ (2.70, 2.71). -/
theorem azimuthal_ratio : (2.70 : ℝ) < (1 + 0.46) / (1 - 0.46) ∧ (1 + 0.46) / (1 - 0.46) < (2.71 : ℝ) := by
  constructor <;> norm_num

/-- SSC bending radius ρ = p/(0.2998 B): 20000 GeV at 6.79 T → between 9.82 and 9.83 km. -/
theorem ssc_radius : (9820 : ℝ) < 20000 / (0.2998 * 6.79) ∧ (20000 / (0.2998 * 6.79) : ℝ) < 9830 := by
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

end WikiPhysics.RoySchwitters
