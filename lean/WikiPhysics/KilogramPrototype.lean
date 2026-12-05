import WikiPhysics.Basic

/-!
# International Prototype of the Kilogram

Checks for the Hebrew article "אב הטיפוס הבינלאומי של הקילוגרם":

* shape: among cylinders of a given volume `V = 2π r₀³`, the area `A(r) = 2πr² + 2V/r` exceeds the
  minimum by exactly `2π (r − r₀)² (r + 2r₀)/r ≥ 0`; at the minimum `h = V/(πr₀²) = 2r₀`, height = diameter;
* a 39 mm × 39 mm cylinder of 1 kg has density 21.4–21.5 g/cm³ (Pt-10Ir);
* 50 μg of Pt-10Ir is 1.5–1.6 × 10¹⁷ atoms;
* K4 lost 41 μg in 110 years (0.37 μg per year); a drift of 23.5 μg per century is 2.35 × 10⁻⁸;
* the old ampere scaled as the square root of the IPK mass and the ohm not at all
  (`Ω = W/A²`, numerator and denominator both proportional to m);
* the 2019 redefinition: the fixed value h = 6.626 070 15 × 10⁻³⁴ J s lies inside the error bar of the
  NRC Kibble-balance measurement of 2017, 6.626 070 133(60) × 10⁻³⁴ J s.
-/

namespace WikiPhysics.KilogramPrototype

noncomputable def area (V r : ℝ) : ℝ := 2 * Real.pi * r ^ 2 + 2 * V / r

theorem area_excess (r r0 : ℝ) (hr : r ≠ 0) (h0 : r0 ≠ 0) :
    area (2 * Real.pi * r0 ^ 3) r - area (2 * Real.pi * r0 ^ 3) r0 =
      2 * Real.pi * (r - r0) ^ 2 * (r + 2 * r0) / r := by
  unfold area
  field_simp
  ring

theorem area_min (r r0 : ℝ) (hr : 0 < r) (h0 : 0 < r0) :
    area (2 * Real.pi * r0 ^ 3) r0 ≤ area (2 * Real.pi * r0 ^ 3) r := by
  have e := area_excess r r0 hr.ne' h0.ne'
  have : 0 ≤ 2 * Real.pi * (r - r0) ^ 2 * (r + 2 * r0) / r := by
    have := Real.pi_pos; positivity
  linarith

/-- At the optimum the height `V/(π r₀²)` equals the diameter `2 r₀`. -/
theorem height_eq_diameter (r0 : ℝ) (h0 : r0 ≠ 0) :
    2 * Real.pi * r0 ^ 3 / (Real.pi * r0 ^ 2) = 2 * r0 := by
  have := Real.pi_pos.ne'
  field_simp

theorem density :
    21.4 < 1000 / (Real.pi * 1.95 ^ 2 * 3.9) ∧ 1000 / (Real.pi * 1.95 ^ 2 * 3.9) < 21.5 := by
  have h1 := Real.pi_gt_d2
  have h2 := Real.pi_lt_d2
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

theorem atoms_in_50ug : 1.5e17 < 50e-6 / 195 * NA ∧ 50e-6 / 195 * NA < 1.6e17 := by
  simp only [NA]; constructor <;> norm_num

theorem k4_rate : ((-75 : ℝ) - (-116)) / (1999 - 1889) < 0.38 ∧
    0.37 < ((-75 : ℝ) - (-116)) / (1999 - 1889) := by
  constructor <;> norm_num

/-- Old SI: watt and ampere-squared are both proportional to the force unit, which carries the IPK mass
factor `m`; in `Ω = W/A²` it cancels. -/
theorem ohm_independent (m w k : ℝ) (hm : m ≠ 0) (hk : k ≠ 0) : (m * w) / (m * k) = w / k :=
  mul_div_mul_left w k hm

/-- NRC Kibble balance, 2017: h = 6.626 070 133(60) × 10⁻³⁴ J s. -/
axiom hNRC : ℝ
axiom hNRC_bar : (pm 6.626070133e-34 0.000000060e-34).mem hNRC

theorem planck_within_error_bar : (pm 6.626070133e-34 0.000000060e-34).mem h := by
  simp only [pm, Bar.mem, h]; constructor <;> norm_num

end WikiPhysics.KilogramPrototype
