import WikiPhysics.Basic

/-!
# Antiproton — אנטיפרוטון

* Experimental axioms with PUBLISHED one-sigma bars: magnetic moments of the antiproton 2.7928473441(42) (BASE 2017, absolute
  value) and the proton 2.79284734463(82), in nuclear magnetons; mass ratios 1836.1526736(23) (ASACUSA 2011) and
  1836.152673426(32) (CODATA 2022).
* `moment_within_error_bar`, `mass_within_error_bar`: the central values agree within the antiproton bar, and the true
  values differ by at most the sum of the bars. This is agreement with CPT symmetry, not a proof of equality.
* `threshold`: 2m² + 2Em = 16m² gives E = 7m. `kinetic`, `speeds`, `flight`, `cyclotron`, `protonium`, `gram`: numbers.
* `ratio_bar`: axiom, BASE 2022, charge-to-mass ratio 1.000000000003 with the published uncertainty 1.6e-11; `ratio_within_error_bar`: 1 lies inside.
* `hminus`: mass of H⁻ over the proton mass from two electrons and the binding energies 13.60 + 0.75 eV (polarisation neglected).
* `cooling`: the cyclotron cooling time 2.58 s/B² of an electron; `threshold_products`: 2mc² per product at threshold.
-/

namespace WikiPhysics.AntiprotonPhysics

noncomputable section

axiom muBar : ℝ
axiom muBar_bar : 2.7928473399 ≤ muBar ∧ muBar ≤ 2.7928473483
axiom muP : ℝ
axiom muP_bar : 2.79284734381 ≤ muP ∧ muP ≤ 2.79284734545

theorem moment_within_error_bar : (2.7928473399 : ℝ) ≤ 2.79284734463 ∧ (2.79284734463 : ℝ) ≤ 2.7928473483 ∧
    |muBar - muP| ≤ 6e-9 := by
  obtain ⟨h1, h2⟩ := muBar_bar
  obtain ⟨h3, h4⟩ := muP_bar
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [abs_le]; constructor <;> norm_num at * <;> linarith

axiom ratioBar : ℝ
axiom ratioBar_bar : 1836.1526713 ≤ ratioBar ∧ ratioBar ≤ 1836.1526759
axiom ratioP : ℝ
axiom ratioP_bar : 1836.152673394 ≤ ratioP ∧ ratioP ≤ 1836.152673458

theorem mass_within_error_bar : (1836.1526713 : ℝ) ≤ 1836.152673426 ∧ (1836.152673426 : ℝ) ≤ 1836.1526759 ∧
    |ratioBar - ratioP| ≤ 3e-6 := by
  obtain ⟨h1, h2⟩ := ratioBar_bar
  obtain ⟨h3, h4⟩ := ratioP_bar
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [abs_le]; constructor <;> norm_num at * <;> linarith

theorem invariant_s (E p m : ℝ) (h : E ^ 2 - p ^ 2 = m ^ 2) : (E + m) ^ 2 - p ^ 2 = 2 * m ^ 2 + 2 * E * m := by
  linear_combination h

theorem threshold (E m : ℝ) (hm : m ≠ 0) (h : 2 * m ^ 2 + 2 * E * m = (4 * m) ^ 2) : E = 7 * m := by
  have h1 : (2 * m) * (E - 7 * m) = 0 := by linear_combination h
  have h2 : (2 * m) ≠ 0 := mul_ne_zero two_ne_zero hm
  linarith [(mul_eq_zero.mp h1).resolve_left h2]

theorem kinetic : (5.62 : ℝ) < 6 * 0.93827 ∧ 6 * 0.93827 < (5.63 : ℝ) := by constructor <;> norm_num

/-- Squares of v/c for the pion and the antiproton at p = 1.19 GeV/c. -/
theorem speeds : (0.993 : ℝ) ^ 2 < 1.19 ^ 2 / (1.19 ^ 2 + 0.1396 ^ 2) ∧ 1.19 ^ 2 / (1.19 ^ 2 + 0.1396 ^ 2) < (0.994 : ℝ) ^ 2 ∧
    (0.785 : ℝ) ^ 2 < 1.19 ^ 2 / (1.19 ^ 2 + 0.9383 ^ 2) ∧ 1.19 ^ 2 / (1.19 ^ 2 + 0.9383 ^ 2) < (0.786 : ℝ) ^ 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

theorem flight : (40.9e-9 : ℝ) < 12.2 / (0.9932 * c) ∧ 12.2 / (0.9932 * c) < (41.1e-9 : ℝ) ∧
    (51.7e-9 : ℝ) < 12.2 / (0.7853 * c) ∧ 12.2 / (0.7853 * c) < (51.9e-9 : ℝ) := by
  unfold c; refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

theorem cyclotron : (29.6e6 : ℝ) < e * 1.945 / (2 * 3.14159 * 1.672622e-27) ∧
    e * 1.945 / (2 * 3.14159 * 1.672622e-27) < (29.7e6 : ℝ) := by unfold e; constructor <;> norm_num

theorem protonium : (57.6 : ℝ) < 52917.7 / (1836.15 / 2) ∧ 52917.7 / (1836.15 / 2) < (57.7 : ℝ) ∧
    (12490 : ℝ) < 13.6057 * (1836.15 / 2) ∧ 13.6057 * (1836.15 / 2) < (12492 : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

theorem gram : (42.9 : ℝ) < 0.002 * c ^ 2 / 4.184e12 ∧ 0.002 * c ^ 2 / 4.184e12 < (43 : ℝ) := by
  unfold c; constructor <;> norm_num

axiom ratioQM : ℝ
axiom ratio_bar : |ratioQM - 1.000000000003| ≤ 0.000000000016

theorem ratio_within_error_bar : |(1 : ℝ) - 1.000000000003| ≤ 0.000000000016 := by
  rw [abs_le]; constructor <;> norm_num

theorem hminus : |(1 + 2 / 1836.15267 - 14.35 / 938.272e6 : ℝ) - 1.0010892187| < 0.0000000003 := by
  rw [abs_lt]; constructor <;> norm_num

theorem cooling : |(3 * 3.14159265 * 8.8541878e-12 * 9.1093837e-31 ^ 3 * 2.99792458e8 ^ 3 / 1.602176634e-19 ^ 4 : ℝ) - 2.58| < 0.01 := by
  rw [abs_lt]; constructor <;> norm_num

theorem cooling_times : |(2.58 / 1.945 ^ 2 : ℝ) - 0.68| < 0.01 ∧ |(2.58 / 1.945 ^ 2 * 1836.15 ^ 3 / 3.156e7 : ℝ) - 134| < 1 := by
  refine ⟨?_, ?_⟩ <;> rw [abs_lt] <;> constructor <;> norm_num

theorem threshold_products (m : ℝ) : (7 * m + m) / 4 = 2 * m := by ring

end

end WikiPhysics.AntiprotonPhysics
