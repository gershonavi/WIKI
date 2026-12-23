import WikiPhysics.Basic

/-!
# The Abbe sine condition — a 100×/1.40 oil-immersion objective

* Experimental axiom: refractive index of standard immersion oil, ISO 8036 (1998, 2015):
  n_e = 1.5180 ± 0.0005 at λ = 546.07 nm, 23 °C. This is a manufacturing tolerance that
  every compliant oil must meet (a specified band), not a statistical error bar of one measurement.
* Within: an objective whose marginal ray leaves the specimen with sin α_o = 0.9223 (α_o ≈ 67.3°)
  has numerical aperture NA = n·sin α_o = 1.400 ± 0.0006 for every oil in the band; by the sine
  condition with M = 100 and an image in air, sin α_i = NA/100 = 0.01400 ± 0.000006; and the Abbe
  resolution λ/(2NA) lies between 194.9 and 195.1 nm. These propagate the ISO band through
  the formulas; they are not independent tests of the sine condition.
* Excluded: a dry objective (n = 1, sin α ≤ 1) and a water objective (n = 1.333) cannot reach NA 1.40.
* Calculations: thin-lens (tangent) law versus sine law: tan − sin = sin·(1 − cos)/cos; at 30° the
  ratio tan/sin = 1/cos satisfies (1/cos)² = 4/3, a 15 % violation.
-/

namespace WikiPhysics.AbbeSineCondition

axiom nOil : ℝ
axiom iso8036 : (pm 1.5180 0.0005).mem nOil

theorem na_within_error_bar (n : ℝ) (hn : (pm 1.5180 0.0005).mem n) :
    (pm 1.4 0.0006).mem (n * 0.9223) := by
  unfold pm Bar.mem at *; obtain ⟨h1, h2⟩ := hn; constructor <;> nlinarith

theorem image_angle_within_error_bar (n : ℝ) (hn : (pm 1.5180 0.0005).mem n) :
    (pm 0.014 0.000006).mem (n * 0.9223 / 100) := by
  unfold pm Bar.mem at *; obtain ⟨h1, h2⟩ := hn; constructor <;> nlinarith

theorem resolution_within_error_bar (n : ℝ) (hn : (pm 1.5180 0.0005).mem n) :
    194.9 ≤ 546.07 / (2 * (n * 0.9223)) ∧ 546.07 / (2 * (n * 0.9223)) ≤ 195.1 := by
  unfold pm Bar.mem at hn; obtain ⟨h1, h2⟩ := hn
  have hpos : 0 < 2 * (n * 0.9223) := by nlinarith
  constructor
  · rw [le_div_iff₀ hpos]; nlinarith
  · rw [div_le_iff₀ hpos]; nlinarith

theorem oil_na : (pm 1.4 0.0006).mem (nOil * 0.9223) := na_within_error_bar nOil iso8036

/-- In air the numerical aperture n·sin α is at most 1, so NA 1.40 is impossible dry. -/
theorem dry_excluded (s : ℝ) (hs : s ≤ 1) : ¬ (pm 1.4 0.0006).mem (1 * s) := by
  unfold pm Bar.mem; rintro ⟨h, _⟩; norm_num at h; linarith

/-- With water (n = 1.333) the bound is 1.333 < 1.3994. -/
theorem water_excluded (s : ℝ) (hs : s ≤ 1) : ¬ (pm 1.4 0.0006).mem (1.333 * s) := by
  unfold pm Bar.mem; rintro ⟨h, _⟩; norm_num at h; linarith

/-- tan x − sin x = sin x · (1 − cos x)/cos x: the thin-lens law departs from the sine law. -/
theorem tan_minus_sin (s c : ℝ) (hc : c ≠ 0) : s / c - s = s * (1 - c) / c := by
  field_simp; ring

/-- At 30°, cos² = 3/4, so (tan/sin)² = 1/cos² = 4/3 (tan/sin ≈ 1.155). -/
theorem thirty_degrees : (1 : ℝ) / (3 / 4) = 4 / 3 := by norm_num

end WikiPhysics.AbbeSineCondition
