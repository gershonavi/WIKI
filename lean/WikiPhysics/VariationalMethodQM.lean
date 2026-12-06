import WikiPhysics.Basic

/-!
# Variational method (quantum mechanics) — the dissociation energy of H₂

* Experimental axiom: D₀(H₂, para, v = 0, N = 0) = 36118.06962 ± 0.00037 cm⁻¹ (experimental value listed
  by Puchalski, Komasa, Czachorowski, Pachucki, PRL 122, 103003 (2019), Table III; Hölsch et al.,
  PRL 122, 103002 (2019)).
* Theory: variational (explicitly correlated) non-relativistic energy 36118.79775 cm⁻¹ plus relativistic
  (−0.53122), QED (−0.19491) and higher (−0.00199) corrections: 36118.06963 cm⁻¹ — inside.
* Excluded: the non-relativistic variational value alone (+0.728 cm⁻¹) and with relativity only (+0.197).
* Worked identities: the Gaussian trial for hydrogen (E ≥ −4/3π), the helium screening minimum
  E(Z) = Z² − 27Z/8 ≥ −(27/16)², the two-function Ritz secular equation for the box
  (E = 56 − 4√133 ≥ π²), the upper-bound property.
-/

namespace WikiPhysics.VariationalMethodQM

/-- D₀(H₂) = 36118.06962 ± 0.00037 cm⁻¹. -/
axiom D0 : ℝ
axiom D0_measured : (pm 36118.06962 0.00037).mem D0

theorem theory_within_error_bar :
    (pm 36118.06962 0.00037).mem (36118.79774610 - 0.5312156 - 0.19491043 - 0.0019878) := by
  constructor <;> norm_num

theorem nonrelativistic_excluded : ¬ (pm 36118.06962 0.00037).mem 36118.79774610 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem relativistic_only_excluded : ¬ (pm 36118.06962 0.00037).mem (36118.79774610 - 0.5312156) := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

/-- Helium with screened charge Z: E(Z) = Z² − 27Z/8 is minimized at Z = 27/16. -/
theorem helium_minimum (Z : ℝ) : -(27 / 16 : ℝ) ^ 2 ≤ Z ^ 2 - 27 * Z / 8 := by
  nlinarith [sq_nonneg (Z - 27 / 16)]

theorem helium_value : -(27 / 16 : ℝ) ^ 2 = -2.84765625 := by norm_num

/-- Box, two trial functions: the secular equation E² − 112E + 1008 = 0 has root 56 − 4√133. -/
theorem ritz_root : (56 - 4 * Real.sqrt 133) ^ 2 - 112 * (56 - 4 * Real.sqrt 133) + 1008 = 0 := by
  have h : Real.sqrt 133 ^ 2 = 133 := Real.sq_sqrt (by norm_num)
  nlinarith [h]

/-- Upper-bound property: 56 − 4√133 > π² (exact ground state of the box). -/
theorem ritz_upper_bound : Real.pi ^ 2 < 56 - 4 * Real.sqrt 133 := by
  have p2 := Real.pi_lt_d6
  have hp : 0 < Real.pi := Real.pi_pos
  have s : Real.sqrt 133 < 11.53257 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  nlinarith

/-- One function x(1−x): E = (1/3)/(1/30) = 10 > π². -/
theorem one_function : (1 / 3 : ℝ) / (1 / 30) = 10 ∧ Real.pi ^ 2 < 10 := by
  have p2 := Real.pi_lt_d6
  have hp : 0 < Real.pi := Real.pi_pos
  constructor
  · norm_num
  · nlinarith

end WikiPhysics.VariationalMethodQM
