import WikiPhysics.Basic

/-!
# Time in physics — muon lifetime dilation, GPS clocks, Planck time

* Experimental axiom: CERN muon storage ring (Bailey et al., Nature 268, 301 (1977)): μ⁺ lifetime
  at γ = 29.327: τ = 64.419 ± 0.058 μs.
* Theory: special-relativistic time dilation τ = γτ₀ with τ₀ = 2.1969811 μs: 64.431 μs — inside.
* Excluded: no dilation (2.197 μs) and a second-order 1 + β²/2 factor (3.295 μs).
* Worked numbers: GPS gravitational (45.7 μs/day) and velocity (7.2 μs/day) shifts, net 38.5 μs/day;
  Planck time 5.39 × 10⁻⁴⁴ s; caesium period; twin paradox 6 years.
-/

namespace WikiPhysics.TimeInPhysics

/-- Bailey et al. 1977: τ(μ⁺, γ = 29.327) = 64.419 ± 0.058 μs. -/
axiom tau_muon : ℝ
axiom tau_muon_measured : (pm 64.419 0.058).mem tau_muon

theorem dilation_within_error_bar : (pm 64.419 0.058).mem (29.327 * 2.1969811) := by
  constructor <;> norm_num

theorem no_dilation_excluded : ¬ (pm 64.419 0.058).mem 2.1969811 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem second_order_excluded : ¬ (pm 64.419 0.058).mem (2.1969811 * (1 + 1 / 2)) := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem gps_gravitational : 45.7 < 3.986004418e14 / c ^ 2 * (1 / 6.371e6 - 1 / 2.656e7) * 86400 * 1e6 ∧
    3.986004418e14 / c ^ 2 * (1 / 6.371e6 - 1 / 2.656e7) * 86400 * 1e6 < 45.75 := by
  unfold c; constructor <;> norm_num

theorem gps_velocity : 7.21 < 3.986004418e14 / (2 * 2.656e7 * c ^ 2) * 86400 * 1e6 ∧
    3.986004418e14 / (2 * 2.656e7 * c ^ 2) * 86400 * 1e6 < 7.22 := by
  unfold c; constructor <;> norm_num

theorem planck_time : 5.391e-44 < Real.sqrt (1.054571817e-34 * 6.67430e-11 / c ^ 5) ∧
    Real.sqrt (1.054571817e-34 * 6.67430e-11 / c ^ 5) < 5.392e-44 := by
  unfold c; constructor
  · exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  · exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

theorem twin : (10 : ℝ) * Real.sqrt (1 - 0.8 ^ 2) = 6 := by
  rw [show (1 : ℝ) - 0.8 ^ 2 = 0.6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num

theorem cs_period : 1.0878e-10 < (1 : ℝ) / 9192631770 ∧ (1 : ℝ) / 9192631770 < 1.0879e-10 := by
  constructor <;> norm_num

end WikiPhysics.TimeInPhysics
