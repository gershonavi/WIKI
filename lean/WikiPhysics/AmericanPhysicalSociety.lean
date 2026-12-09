import WikiPhysics.Basic

/-!
# American Physical Society — the Pound–Rebka experiment

* Experimental axiom: Pound & Snider, Phys. Rev. 140, B788 (1965): measured/predicted gravitational shift
  over the 22.5 m Jefferson tower, 0.9990 ± 0.0076.
* Theory: the equivalence principle gives Δν/ν = gh/c², i.e. ratio 1 — inside.
* Excluded: no gravitational shift (ratio 0) and a shift twice the Newtonian-equivalence value (ratio 2).
* Worked numbers: gh/c² = 2.455 × 10⁻¹⁵, the equivalent Doppler speed, the ⁵⁷Fe line width ratio,
  and the GPS clock offset.
-/

namespace WikiPhysics.AmericanPhysicalSociety

axiom ratio : ℝ
axiom ratio_measured : (pm 0.9990 0.0076).mem ratio

theorem equivalence_within_error_bar : (pm 0.9990 0.0076).mem 1 := by
  constructor <;> norm_num

theorem no_shift_excluded : ¬ (pm 0.9990 0.0076).mem 0 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem double_shift_excluded : ¬ (pm 0.9990 0.0076).mem 2 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

/-- Accelerated-lab derivation: v = g (h/c), and v/c = g h/c². -/
theorem doppler_equivalence (g h c : ℝ) (hc : c ≠ 0) : (g * (h / c)) / c = g * h / c ^ 2 := by
  field_simp

theorem tower_shift : (2.45e-15 : ℝ) < 9.80665 * 22.5 / 299792458 ^ 2 ∧
    (9.80665 * 22.5 / 299792458 ^ 2 : ℝ) < 2.46e-15 := by
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

/-- ⁵⁷Fe natural width ħ/τ with τ = 141 ns, relative to 14.4125 keV, exceeds the shift by more than 130×. -/
theorem linewidth_ratio : (130 : ℝ) * (9.80665 * 22.5 / 299792458 ^ 2) < 6.582119569e-16 / 1.41e-7 / 14412.5 := by
  have h2 : (3.2e-13 : ℝ) < 6.582119569e-16 / 1.41e-7 / 14412.5 := by
    rw [lt_div_iff₀ (by norm_num), lt_div_iff₀ (by norm_num)]; norm_num
  calc 130 * (9.80665 * 22.5 / 299792458 ^ 2) < 130 * (2.46e-15 : ℝ) :=
        mul_lt_mul_of_pos_left tower_shift.2 (by norm_num)
    _ < 3.2e-13 := by norm_num
    _ < _ := h2

/-- GPS: gravitational blueshift GM/c²(1/R − 1/r) minus the velocity term GM/(2rc²), per day, between 38 and 39 μs. -/
theorem gps_offset :
    (38e-6 : ℝ) < (3.986004418e14 / 299792458 ^ 2 * (1 / 6.371e6 - 1 / 26.571e6)
      - 3.986004418e14 / (2 * 26.571e6 * 299792458 ^ 2)) * 86400 ∧
    (3.986004418e14 / 299792458 ^ 2 * (1 / 6.371e6 - 1 / 26.571e6)
      - 3.986004418e14 / (2 * 26.571e6 * 299792458 ^ 2)) * 86400 < (39e-6 : ℝ) := by
  constructor <;> norm_num

end WikiPhysics.AmericanPhysicalSociety
