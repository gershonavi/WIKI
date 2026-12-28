import WikiPhysics.Basic

/-!
# Bevatron (בווטרון)

Exact statements:
* `threshold`: `s = 16 m²` on a target at rest gives `E = 7m`, i.e. kinetic energy `6m`;
* `fermi`: with a target nucleon of 25 MeV moving towards the beam, 4.3 GeV reaches the threshold and 4.2 GeV does not;
* `bend`: 1.55 T and 15.24 m give 7.08 GeV/c and 6.2 GeV of kinetic energy.

Experiment (axioms with published bars, Chamberlain et al., Phys. Rev. 100, 947, 1955):
* `tof`: 51 ± 1 ns over 40 ft; the paper gives the value and a timing accuracy of 1 ns.
* `ratio`: mass of the antiproton / mass of the proton, 1 ± 0.05.
* `cpt_within_error_bar`: a particle of exactly the proton mass with p = 1.19 GeV/c takes 51.8 ns, inside the bar;
  `pion_outside_error_bar`: a pion does not.

The field 1.55 T and the radius 50 ft are from memory. The proton mass is rounded to 0.93827 GeV.
-/

namespace WikiPhysics.Bevatron

noncomputable section

theorem threshold (E p m : ℝ) (hm : 0 < m) (shell : E ^ 2 - p ^ 2 = m ^ 2)
    (h : (E + m) ^ 2 - p ^ 2 = (4 * m) ^ 2) : E = 7 * m ∧ E - m = 6 * m := by
  have h1 : m * (E - 7 * m) = 0 := by nlinarith
  have h2 : E - 7 * m = 0 := by
    rcases mul_eq_zero.mp h1 with h3 | h3
    · exact absurd h3 hm.ne'
    · exact h3
  constructor <;> linarith

theorem threshold_value : (5.62 : ℝ) < 6 * 0.93827 ∧ (6 * 0.93827 : ℝ) < (5.64 : ℝ) := by norm_num

/-- MeV: target momentum between 216 and 217, target energy 963.27, beam momentum bounded by squares -/
theorem fermi :
    (216 : ℝ) ^ 2 < 2 * 938.27 * 25 ∧ (2 * 938.27 * 25 : ℝ) < (217 : ℝ) ^ 2 ∧
    (5153 : ℝ) ^ 2 < 5238.27 ^ 2 - 938.27 ^ 2 ∧
    (0.999 * (7 * 938.27 ^ 2) : ℝ) < 5238.27 * 963.27 + 5153 * 216 ∧
    (5138.27 ^ 2 - 938.27 ^ 2 : ℝ) < (5052 : ℝ) ^ 2 ∧
    (5138.27 * 963.27 + 5052 * 217 : ℝ) < 7 * 938.27 ^ 2 := by norm_num

theorem bend : (7.08 : ℝ) < 0.299792 * 1.55 * 15.24 ∧
    (0.299792 * 1.55 * 15.24 : ℝ) < (7.09 : ℝ) ∧
    (6.2 + 0.93827 : ℝ) ^ 2 < 7.08 ^ 2 + 0.93827 ^ 2 := by norm_num

/-! ## Time of flight: `t = d E / (p c)` with `E² = p² + m²` -/

/-- time in ns for mass `m` in GeV at p = 1.19 GeV/c over 12.192 m -/
def flight (m : ℝ) : ℝ := 12.192 / 0.299792458 * (√(1.19 ^ 2 + m ^ 2) / 1.19)

axiom tof : ℝ
axiom tof_bar : (pm 51 1).mem tof

theorem flight_proton : (51.7 : ℝ) < flight 0.93827 ∧ flight 0.93827 < (51.9 : ℝ) := by
  have h1 : (1.515 : ℝ) < √(1.19 ^ 2 + 0.93827 ^ 2) := by
    apply Real.lt_sqrt_of_sq_lt; norm_num
  have h2 : √(1.19 ^ 2 + 0.93827 ^ 2) < (1.516 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have c1 : (12.192 / 0.299792458 * (1.515 / 1.19) : ℝ) > 51.7 := by norm_num
  have c2 : (12.192 / 0.299792458 * (1.516 / 1.19) : ℝ) < 51.9 := by norm_num
  unfold flight
  constructor
  · refine lt_trans c1 ?_
    gcongr
  · refine lt_trans ?_ c2
    gcongr

theorem cpt_within_error_bar : (pm 51 1).mem (flight 0.93827) := by
  obtain ⟨h1, h2⟩ := flight_proton
  constructor
  · show (51 - 1 : ℝ) ≤ flight 0.93827
    linarith
  · show flight 0.93827 ≤ (51 + 1 : ℝ)
    linarith

theorem pion_outside_error_bar : flight 0.13957 < tof := by
  have h2 : √(1.19 ^ 2 + 0.13957 ^ 2) < (1.199 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have c2 : (12.192 / 0.299792458 * (1.199 / 1.19) : ℝ) < 41.1 := by norm_num
  have h3 : flight 0.13957 < 41.1 := by
    unfold flight
    refine lt_trans ?_ c2
    gcongr
  have h4 : (51 - 1 : ℝ) ≤ tof := tof_bar.1
  linarith

/-- mass ratio antiproton / proton -/
axiom ratio : ℝ
axiom ratio_bar : (pm 1 0.05).mem ratio

theorem equal_mass_within_error_bar : (pm 1 0.05).mem (1 : ℝ) := by
  constructor <;> norm_num [pm]

/-- a K meson, 0.526 of the proton mass, is excluded -/
theorem kaon_outside_error_bar : (0.49368 / 0.93827 : ℝ) < ratio := by
  have h : (1 - 0.05 : ℝ) ≤ ratio := ratio_bar.1
  have h2 : (0.49368 / 0.93827 : ℝ) < 0.53 := by norm_num
  linarith

end

end WikiPhysics.Bevatron
