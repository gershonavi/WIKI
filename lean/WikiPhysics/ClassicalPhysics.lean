import WikiPhysics.Basic

/-!
# Classical physics — פיזיקה קלאסית

* `rayleigh_jeans_overestimates`: kT ≥ hν/(e^{hν/kT} − 1), written as x ≤ eˣ − 1.
* `collapse_time`: t(r) = (a³ − r³)/(4 r₀² c) satisfies r′ = −(4/3) r₀² c / r²; `collapse_value`: 1.56e-11 s for hydrogen.
* `kinetic_correction`: to first order the ratio of the relativistic and classical kinetic energies differs from 1 by 3v²/4c² (numbers for a jet).
* `gps_net`: 45.7 − 7.2 = 38.5 μs per day.

**Experimental axiom**: the molar heat capacity of nitrogen at constant volume at 300 K, 20.8 ± 0.1 J/(mol K); handbook value, the bar is OURS.
`five_halves_within_error_bar`: (5/2)R, i.e. rotation without vibration, is in the bar.
`classical_equipartition_excluded`: the full classical value (7/2)R is not.

**Not checked:** Larmor's formula, the spreading of wave packets, the mode count of a cavity.
-/

namespace WikiPhysics.ClassicalPhysics

noncomputable section

theorem rayleigh_jeans_overestimates (x : ℝ) : x ≤ Real.exp x - 1 := by
  have := Real.add_one_le_exp x
  linarith

theorem collapse_time (a k r : ℝ) (hk : k ≠ 0) (hr : r ≠ 0) :
    HasDerivAt (fun s : ℝ => (a ^ 3 - s ^ 3) / (4 * k)) (1 / (-(4 / 3) * k / r ^ 2)) r := by
  have h1 := ((hasDerivAt_pow 3 r).const_sub (a ^ 3)).div_const (4 * k)
  convert h1 using 1
  push_cast
  first | (field_simp; done) | (field_simp; ring1) | (field_simp; norm_num)

theorem collapse_value : |(5.29177e-11) ^ 3 / (4 * (2.81794e-15) ^ 2 * c) - (1.556e-11 : ℝ)| < 0.001e-11 := by
  unfold c; rw [abs_lt]; constructor <;> norm_num

theorem kinetic_correction : (3 : ℝ) / 4 * (250 / 299792458) ^ 2 < 1e-12 := by norm_num

theorem gps_net : (45.7 - 7.2 : ℚ) = 38.5 := by norm_num

axiom Cv_N2 : ℝ
/-- J/(mol K), handbook value, our bar -/
axiom Cv_N2_bar : (pm 20.8 0.1).mem Cv_N2

theorem five_halves_within_error_bar : (pm 20.8 0.1).mem (5 / 2 * R) := by
  unfold R kB NA; constructor <;> norm_num [pm]

theorem classical_equipartition_excluded : Cv_N2 < 7 / 2 * R := by
  obtain ⟨_, u⟩ := Cv_N2_bar
  have h1 : (20.8 + 0.1 : ℝ) < 7 / 2 * R := by unfold R kB NA; norm_num
  exact lt_of_le_of_lt u h1

end

end WikiPhysics.ClassicalPhysics
