import WikiPhysics.Basic

/-!
# Planck's law — חוק פלאנק

* `modes`: (1/8)(4π/3)(2Lν/c)³·2/L³ = 8πν³/(3c³), and its derivative 8πν²/c³.
* `wavelength_form`: B_ν·c/λ² with ν = c/λ is 2hc²/λ⁵·f.
* `wien_peak_below_five`: a solution of x = 5(1 − e^{−x}) is smaller than 5; `wien_constant`: hc/(4.9651 k) is 2898 μm K.
* `planck_below_classical`: x/(e^x − 1) ≤ 1 for x > 0.
* `einstein_detailed_balance`: the relation of the A and B coefficients gives Planck's form.
* `stefan_formula`: the numerical value of 2π⁵k⁴/(15h³c²).
* `planck_1900`: h and k from the two numbers that Planck used, compared with the exact SI values.
* examples: Sun, Earth.

**Experimental axiom:** σ = 5.66967(76)e−8 W m⁻² K⁻⁴ (Quinn and Martin 1985, published bar).
`stefan_within_error_bar`: the value from h, k, c lies inside. The measurement used the kelvin defined by the triple point of water, which agrees with
today's kelvin far better than the bar.

**Not checked:** the integral π⁴/15, the percentages in the visible band, Planck's inputs of 1900 (they had no published error bars).
-/

namespace WikiPhysics.PlanckRadiationLaw

noncomputable section

open Real

theorem modes (L nu c : ℝ) (hL : L ≠ 0) (hc : c ≠ 0) :
    2 * (1 / 8 * (4 * π / 3 * (2 * L * nu / c) ^ 3)) / L ^ 3 = 8 * π * nu ^ 3 / (3 * c ^ 3) := by
  first | (field_simp; done) | (field_simp; ring1)

theorem mode_density (c nu : ℝ) : HasDerivAt (fun x : ℝ => 8 * π / (3 * c ^ 3) * x ^ 3) (8 * π * nu ^ 2 / c ^ 3) nu := by
  have h1 := (hasDerivAt_pow 3 nu).const_mul (8 * π / (3 * c ^ 3))
  convert h1 using 1
  rcases eq_or_ne c 0 with h0 | h0
  · subst h0; simp
  · push_cast
    first | (field_simp; done) | (field_simp; ring1) | (field_simp; norm_num; ring1)

theorem wavelength_form (hh c l f : ℝ) (hc : c ≠ 0) (hl : l ≠ 0) :
    2 * hh * (c / l) ^ 3 / c ^ 2 * f * (c / l ^ 2) = 2 * hh * c ^ 2 / l ^ 5 * f := by
  first | (field_simp; done) | (field_simp; ring1)

theorem planck_below_classical (x : ℝ) (hx : 0 < x) : x / (Real.exp x - 1) ≤ 1 := by
  have h1 := Real.add_one_le_exp x
  have h2 : 0 < Real.exp x - 1 := by linarith
  rw [div_le_iff₀ h2]; linarith

theorem einstein_detailed_balance (A B u N1 N2 X : ℝ) (hB : B ≠ 0) (hN : N2 ≠ 0) (hX : X - 1 ≠ 0) (h1 : N1 = X * N2)
    (h : B * u * N1 = A * N2 + B * u * N2) : u = A / B * (1 / (X - 1)) := by
  have h2 : N2 * (B * u * (X - 1) - A) = 0 := by rw [h1] at h; linear_combination h
  have h3 : B * u * (X - 1) = A := by
    rcases mul_eq_zero.mp h2 with h4 | h4
    · exact absurd h4 hN
    · linarith
  rw [← h3]
  first | (field_simp; done) | (field_simp; ring1)

theorem wien_constant : |WikiPhysics.h * c / (4.9651 * kB) * 1e6 - 2897.8| < (0.1 : ℝ) := by
  unfold WikiPhysics.h c kB
  rw [abs_lt]; constructor <;> norm_num

/-- at a root of x = 5 (1 − e^{−x}) the root is below 5 -/
theorem wien_peak_below_five (x : ℝ) (h : x = 5 * (1 - Real.exp (-x))) : x < 5 := by
  have := Real.exp_pos (-x); linarith

def sigma : ℝ := 2 * π ^ 5 * kB ^ 4 / (15 * WikiPhysics.h ^ 3 * c ^ 2)

/-- the part of σ without π⁵ -/
theorem sigma_split : sigma = π ^ 5 * (2 * kB ^ 4 / (15 * WikiPhysics.h ^ 3 * c ^ 2)) := by
  unfold sigma; ring

theorem pi_five_fine : (306.0193 : ℝ) < π ^ 5 ∧ π ^ 5 < 306.0199 := by
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  constructor
  · calc (306.0193 : ℝ) < 3.141592 ^ 5 := by norm_num
      _ ≤ π ^ 5 := by gcongr
  · calc π ^ 5 ≤ 3.141593 ^ 5 := by gcongr
      _ < 306.0199 := by norm_num

theorem stefan_formula : (5.6703e-8 : ℝ) < sigma ∧ sigma < 5.6704e-8 := by
  rw [sigma_split]
  obtain ⟨h1, h2⟩ := pi_five_fine
  have k1 : (1.852944e-10 : ℝ) < 2 * kB ^ 4 / (15 * WikiPhysics.h ^ 3 * c ^ 2) := by
    unfold kB WikiPhysics.h c; norm_num
  have k2 : 2 * kB ^ 4 / (15 * WikiPhysics.h ^ 3 * c ^ 2) < (1.852945e-10 : ℝ) := by
    unfold kB WikiPhysics.h c; norm_num
  constructor
  · calc (5.6703e-8 : ℝ) < 306.0193 * 1.852944e-10 := by norm_num
      _ ≤ π ^ 5 * (2 * kB ^ 4 / (15 * WikiPhysics.h ^ 3 * c ^ 2)) := mul_le_mul h1.le k1.le (by norm_num) (by positivity)
  · calc π ^ 5 * (2 * kB ^ 4 / (15 * WikiPhysics.h ^ 3 * c ^ 2)) ≤ 306.0199 * 1.852945e-10 :=
          mul_le_mul h2.le k2.le (by unfold kB WikiPhysics.h c; positivity) (by norm_num)
      _ < 5.6704e-8 := by norm_num

axiom sigmaMeasured : ℝ
axiom sigmaMeasured_bar : (pm 5.66967e-8 0.00076e-8).mem sigmaMeasured

theorem stefan_within_error_bar : (pm 5.66967e-8 0.00076e-8).mem sigma := by
  obtain ⟨h1, h2⟩ := stefan_formula
  constructor
  · show (5.66967e-8 : ℝ) - 0.00076e-8 ≤ _
    refine le_trans ?_ h1.le; norm_num
  · show _ ≤ (5.66967e-8 : ℝ) + 0.00076e-8
    refine le_trans h2.le ?_; norm_num

theorem planck_1900 : |4.9651 * 0.00294 / 2.998e8 - 4.869e-11| < (0.001e-11 : ℝ) ∧ |(1.1682e8 : ℝ) * (4.866e-11) ^ 3 - 1.346e-23| < 0.001e-23 ∧
    |(1.346e-23 : ℝ) * 4.866e-11 - 6.55e-34| < 0.001e-34 := by
  refine ⟨?_, ?_, ?_⟩ <;> (rw [abs_lt]; constructor <;> norm_num)

theorem planck_error : (0.011 : ℝ) < 1 - 6.55e-34 / WikiPhysics.h ∧ 1 - 6.55e-34 / WikiPhysics.h < 0.012 ∧
    (0.025 : ℝ) < 1 - 1.346e-23 / kB ∧ 1 - 1.346e-23 / kB < 0.0252 := by
  unfold WikiPhysics.h kB
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

theorem sun_and_earth : |(5.6704e-8 : ℝ) * 5772 ^ 4 / 215.03 ^ 2 - 1361| < 1 ∧ |(5.6704e-8 : ℝ) * 254.6 ^ 4 - 0.7 * 1361 / 4| < 0.2 := by
  constructor <;> (rw [abs_lt]; constructor <;> norm_num)

end

end WikiPhysics.PlanckRadiationLaw
