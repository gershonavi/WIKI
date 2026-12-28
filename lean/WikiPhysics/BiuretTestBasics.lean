import Mathlib

/-!
# Biuret test — מבחן ביאורט

* `two_cuvettes`: transmissions multiply, absorbances add (Beer–Lambert).
* `calibration`: the example standards lie on A = 0.050 + 0.0060 c, and 0.482 gives 72 g/L; `forgotten_blank`: without the blank the answer is 80.33.
* `photon_energy`, `bonds_per_gram`, `copper_capacity`: worked numbers.
* `biuret_agrees`: PUBLISHED values from the certificate of NIST SRM 927g: certified 68.4 ± 0.3 g/L, biuret 70.4 ± 3.2 g/L (both 95 % intervals, axioms).
  Every certified value lies inside the biuret interval; the reverse containment fails for the central biuret value (`not_equally_precise`).
-/

namespace WikiPhysics.BiuretTestBasics

noncomputable section

/-- absorbance as a natural logarithm of the ratio of intensities (the base only changes the unit) -/
def absorbance (I0 I : ℝ) : ℝ := Real.log (I0 / I)

theorem two_cuvettes (I0 I1 I2 : ℝ) (h0 : 0 < I0) (h1 : 0 < I1) (h2 : 0 < I2) :
    absorbance I0 I1 + absorbance I1 I2 = absorbance I0 I2 := by
  unfold absorbance
  rw [← Real.log_mul (by positivity) (by positivity)]
  congr 1
  first | (field_simp; done) | (field_simp; ring)

def line (c : ℝ) : ℝ := 0.050 + 0.0060 * c

theorem calibration : line 0 = 0.050 ∧ line 20 = 0.170 ∧ line 40 = 0.290 ∧ line 60 = 0.410 ∧ line 80 = 0.530 ∧ line 72 = 0.482 := by
  unfold line; refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem forgotten_blank : (80.3 : ℝ) < 0.482 / 0.0060 ∧ (0.482 : ℝ) / 0.0060 < 80.4 := by constructor <;> norm_num

theorem photon_energy : (1.55 : ℝ) = 1240 / 800 ∧ (2.29 : ℝ) < 1240 / 540 ∧ (1240 : ℝ) / 540 < 2.30 := by refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- millimoles of peptide bonds per gram: bovine albumin and human insulin -/
theorem bonds_per_gram : (8.76 : ℝ) < 582 / 66430 * 1000 ∧ (582 : ℝ) / 66430 * 1000 < 8.77 ∧ (8.43 : ℝ) < 49 / 5808 * 1000 ∧ (49 : ℝ) / 5808 * 1000 < 8.44 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- grams of protein that can use up the copper of 5 mL reagent at four nitrogens per ion; the serum sample brings 0.007 g -/
theorem copper_capacity : (0.0137 : ℝ) < 1.5 / 249.7 * 5 / 1000 * 4 * 1000 / 8.76 ∧ (1.5 : ℝ) / 249.7 * 5 / 1000 * 4 * 1000 / 8.76 < 0.0138 ∧
    (0.0001 : ℝ) * 70 = 0.007 := by refine ⟨by norm_num, by norm_num, by norm_num⟩

axiom certified : ℝ
axiom certified_ci : |certified - 68.4| ≤ 0.3
axiom biuret : ℝ
axiom biuret_ci : |biuret - 70.4| ≤ 3.2

theorem biuret_agrees : |certified - 70.4| < 3.2 := by
  have h := abs_le.mp certified_ci
  rw [abs_lt]; constructor <;> linarith [h.1, h.2]

theorem not_equally_precise : ¬ |(70.4 : ℝ) - 68.4| ≤ 0.3 := by
  rw [abs_le]; norm_num

theorem greatest_difference : |biuret - certified| < 5.6 := by
  have h := abs_le.mp certified_ci
  have k := abs_le.mp biuret_ci
  rw [abs_lt]; constructor <;> linarith [h.1, h.2, k.1, k.2]

end

end WikiPhysics.BiuretTestBasics
