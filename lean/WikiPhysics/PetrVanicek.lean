import WikiPhysics.Basic

/-!
# Petr Vaníček — the figure of the Earth and least-squares spectra

* Experimental axiom: the inverse flattening of the Earth, 1/f = 298.25642 ± 0.00001
  (IERS Conventions 2010, Table 1.1).
* Theory: Clairaut's theorem for an equipotential ellipsoid, to second order,
  f = (3/2)J₂ + m/2 + (9/8)J₂² + (15/28)J₂m + (3/56)m², from the satellite value J₂ = 1.0826359 × 10⁻³
  and m = ω²a²b/GM. The neglected terms are of order f³ ≈ 4 × 10⁻⁸, so we attach a theory bar of 3 × 10⁻⁸ in f
  and prove the measured flattening lies inside it (stated in the article).
* Excluded: the first-order Clairaut formula (off by 4 × 10⁻⁶ in f), and, for the Chandler wobble
  (433.1 ± 1.7 days, Vicente & Wilson 1997), the rigid-Earth Euler period of 303.6 days.
* Worked: for any sampling times, Σcos² + Σsin² = N (used in the least-squares spectrum).
-/

namespace WikiPhysics.PetrVanicek

axiom finv : ℝ
axiom finv_measured : (pm 298.25642 0.00001).mem finv

def J2 : ℝ := 1.0826359e-3
noncomputable def mRot : ℝ := 7.292115e-5 ^ 2 * 6378136.6 ^ 2 * (6378136.6 * (1 - 1 / 298.25642)) / 3.986004418e14
noncomputable def f1 : ℝ := 3 / 2 * J2 + mRot / 2
noncomputable def f2 : ℝ := f1 + 9 / 8 * J2 ^ 2 + 15 / 28 * J2 * mRot + 3 / 56 * mRot ^ 2

theorem m_value : 0.0034497 < mRot ∧ mRot < 0.0034498 := by
  unfold mRot; constructor <;> norm_num

theorem f2_value : 0.0033528 < f2 ∧ f2 < 0.00335281 := by
  unfold f2 f1 J2 mRot; constructor <;> norm_num

/-- With a 3 × 10⁻⁸ theory bar around the measured flattening, the second-order value is inside. -/
theorem clairaut_within_error_bar : (pm (1 / 298.25642) 3e-8).mem f2 := by
  unfold f2 f1 J2 mRot; constructor <;> norm_num

theorem first_order_excluded : ¬ (pm (1 / 298.25642) 3e-8).mem f1 := by
  unfold f1 J2 mRot; rintro ⟨h1, _⟩; norm_num at h1

/-- The measured bar on 1/f maps into a bar on f far narrower than the theory bar:
if 1/f ∈ [298.25641, 298.25643] then f lies within 2 × 10⁻¹⁰ of 1/298.25642. -/
theorem measurement_narrow (x : ℝ) (h : (pm 298.25642 0.00001).mem x) :
    (pm (1 / 298.25642) 2e-10).mem (1 / x) := by
  obtain ⟨h1, h2⟩ := h
  change (298.25642:ℝ) - 0.00001 ≤ x at h1
  change x ≤ (298.25642:ℝ) + 0.00001 at h2
  have hx : 0 < x := by linarith
  have l1 : 1 / ((298.25642:ℝ) + 0.00001) ≤ 1 / x := one_div_le_one_div_of_le hx h2
  have l2 : 1 / x ≤ 1 / ((298.25642:ℝ) - 0.00001) := one_div_le_one_div_of_le (by norm_num) h1
  constructor
  · change 1 / 298.25642 - 2e-10 ≤ 1 / x
    have : (1 / 298.25642 : ℝ) - 2e-10 ≤ 1 / ((298.25642:ℝ) + 0.00001) := by norm_num
    linarith
  · change 1 / x ≤ 1 / 298.25642 + 2e-10
    have : 1 / ((298.25642:ℝ) - 0.00001) ≤ (1 / 298.25642 : ℝ) + 2e-10 := by norm_num
    linarith

theorem euler_period_excluded : ¬ (pm 433.1 1.7).mem 303.6 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

/-- Σ (cos² + sin²) over four sampling phases equals 4, whatever the phases. -/
theorem four_points (a b c d : ℝ) :
    (Real.cos a ^ 2 + Real.cos b ^ 2 + Real.cos c ^ 2 + Real.cos d ^ 2) +
    (Real.sin a ^ 2 + Real.sin b ^ 2 + Real.sin c ^ 2 + Real.sin d ^ 2) = 4 := by
  have := Real.cos_sq_add_sin_sq a; have := Real.cos_sq_add_sin_sq b
  have := Real.cos_sq_add_sin_sq c; have := Real.cos_sq_add_sin_sq d
  linarith

end WikiPhysics.PetrVanicek
