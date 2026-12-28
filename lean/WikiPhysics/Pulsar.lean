import WikiPhysics.Basic

/-!
# Pulsar — פולסר

* `breakup`: ω² R ≤ G M / R² with M = (4/3)π R³ ρ gives ρ ≥ 3ω²/(4πG); `min_density_formula` rewrites it as 3π f²/G.
* `spin_down_age`: if P P′ = K then t = (P² − P₀²)/(2K) has the right derivative; `crab_age_exceeds`: the characteristic age of the Crab pulsar
  exceeds the 914 years between the supernova of 1054 and 1968.
* `dispersion_delay`: 1.35 s between 0.4 and 1.4 GHz for DM = 56.8; `surface_speed`: 0.18 c at the equator.

**Experimental axioms**: the rotation frequency of PSR J1748−2446ad, 716.36 ± 0.01 Hz (the published error is far smaller; the bar is OURS and only covers
rounding) and G = 6.67430(15)e−11 (CODATA 2022).
`white_dwarf_excluded`: the mean density must exceed 7e16 kg/m³, thousands of times above the highest density of a white dwarf (about 1e13 kg/m³).

**Not checked:** the magnetic dipole formula, the equation of state, the death line, relativistic corrections to the breakup limit.
-/

namespace WikiPhysics.Pulsar

noncomputable section

theorem breakup (G ρ r w : ℝ) (hr : 0 < r) (h : w ^ 2 * r ≤ G * (4 / 3 * Real.pi * r ^ 3 * ρ) / r ^ 2) :
    3 * w ^ 2 ≤ 4 * Real.pi * G * ρ := by
  have e1 : G * (4 / 3 * Real.pi * r ^ 3 * ρ) / r ^ 2 = (4 / 3 * Real.pi * G * ρ) * r := by
    have : r ≠ 0 := hr.ne'
    first | (field_simp; done) | (field_simp; ring1)
  rw [e1] at h
  have := le_of_mul_le_mul_right h hr
  linarith

theorem min_density_formula (f G : ℝ) (hG : G ≠ 0) :
    3 * (2 * Real.pi * f) ^ 2 / (4 * Real.pi * G) = 3 * Real.pi * f ^ 2 / G := by
  have hp := Real.pi_ne_zero
  first | (field_simp; done) | (field_simp; ring1)

theorem spin_down_age (P P' : ℝ → ℝ) (P0 K t : ℝ) (hK : K ≠ 0) (hP : HasDerivAt P (P' t) t) (h : P t * P' t = K) :
    HasDerivAt (fun s => (P s ^ 2 - P0 ^ 2) / (2 * K)) 1 t := by
  have h1 := ((hP.pow 2).sub_const (P0 ^ 2)).div_const (2 * K)
  convert h1 using 1
  push_cast
  rw [eq_div_iff (mul_ne_zero two_ne_zero hK)]
  linear_combination -(2 : ℝ) * h

theorem crab_age_exceeds : (914 : ℝ) < 0.0331 / (2 * 4.226e-13) / 3.156e7 := by norm_num

theorem dispersion_delay : |4.1488 * 56.8 * (1 / 0.4 ^ 2 - 1 / 1.4 ^ 2) - (1352.6 : ℝ)| < 0.1 := by
  rw [abs_lt]; constructor <;> norm_num

axiom G_N : ℝ
/-- CODATA 2022 -/
axiom G_N_bar : (pm 6.67430e-11 0.00015e-11).mem G_N
axiom f_ad : ℝ
/-- Hz; our bar -/
axiom f_ad_bar : (pm 716.36 0.01).mem f_ad

theorem white_dwarf_excluded : (7e16 : ℝ) < 3 * Real.pi * f_ad ^ 2 / G_N := by
  obtain ⟨a, b⟩ := G_N_bar
  obtain ⟨p, _⟩ := f_ad_bar
  have hG0 : (0 : ℝ) < G_N := lt_of_lt_of_le (by norm_num) a
  have hG1 : G_N < (6.68e-11 : ℝ) := lt_of_le_of_lt b (by norm_num)
  have hf : (716 : ℝ) ≤ f_ad := le_trans (by norm_num) p
  have hf2 : (716 : ℝ) ^ 2 ≤ f_ad ^ 2 := by nlinarith
  have hp := Real.pi_gt_d4
  rw [lt_div_iff₀ hG0]
  have h1 : (7e16 : ℝ) * G_N < 7e16 * 6.68e-11 := by linarith
  have h2 : (7e16 * 6.68e-11 : ℝ) < 3 * 3.1415 * 716 ^ 2 := by norm_num
  have h3 : (3 * 3.1415 * 716 ^ 2 : ℝ) ≤ 3 * Real.pi * f_ad ^ 2 := by nlinarith
  linarith

theorem surface_speed : |2 * Real.pi * 12000 * 716.36 / c - (0.180 : ℝ)| < 0.001 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have e1 : 2 * Real.pi * 12000 * 716.36 / c = Real.pi * (2 * 12000 * 716.36 / c) := by ring
  have k1 : (0.05734 : ℝ) < 2 * 12000 * 716.36 / c := by unfold c; norm_num
  have k2 : 2 * 12000 * 716.36 / c < (0.05736 : ℝ) := by unfold c; norm_num
  rw [e1, abs_lt]; constructor <;> nlinarith

end

end WikiPhysics.Pulsar
