import WikiPhysics.Basic

/-!
# Superinjection (הזרקת-על)

No experimental axiom. The band offset of Al₀.₃Ga₀.₇As/GaAs (`ΔE_c ≈ 0.25 eV`, from the
common 67 % : 33 % split of the gap difference) and `kT = 25.85 meV` are input numbers.

Exact checks:
* with a common electron quasi-Fermi level `F`, `n₁ = N_c1 e^{-(E_c1 - F)/kT}` and
  `n₂ = N_c2 e^{-(E_c1 - ΔE_c - F)/kT}` give `n₂ = n₁ (N_c2/N_c1) e^{ΔE_c/kT}`;
* the Boltzmann factor `e^{0.25/0.02585}` exceeds 10⁴;
* `e^{ΔE/kT} > 1` for any positive offset, so the narrow-gap side always holds more electrons
  than the emitter when `N_c2 = N_c1`.
-/

namespace WikiPhysics.Superinjection

open Real

theorem superinjection_ratio (Nc1 Nc2 Ec1 dEc F kT : ℝ) (h1 : Nc1 ≠ 0) :
    Nc2 * exp (-(Ec1 - dEc - F) / kT)
      = (Nc1 * exp (-(Ec1 - F) / kT)) * (Nc2 / Nc1) * exp (dEc / kT) := by
  have hsum : -(Ec1 - dEc - F) / kT = -(Ec1 - F) / kT + dEc / kT := by ring
  rw [hsum, exp_add]
  have hc : Nc1 * (Nc2 / Nc1) = Nc2 := by field_simp
  linear_combination (-(exp (-(Ec1 - F) / kT) * exp (dEc / kT))) * hc

theorem exp_nine_gt : (8000 : ℝ) < exp 9 := by
  have h3 : exp 9 = (exp 1 * exp 1 * exp 1) * (exp 1 * exp 1 * exp 1) * (exp 1 * exp 1 * exp 1) := by
    simp only [← exp_add]; norm_num
  have he := exp_one_gt_d9
  have h1 : (2.718 : ℝ) < exp 1 := by linarith
  have h2 : (7.387 : ℝ) < exp 1 * exp 1 := by nlinarith
  have h3' : (20.07 : ℝ) < exp 1 * exp 1 * exp 1 := by nlinarith
  have h4 : (402.8 : ℝ) < (exp 1 * exp 1 * exp 1) * (exp 1 * exp 1 * exp 1) := by nlinarith
  rw [h3]
  nlinarith

theorem boltzmann_factor_gt : (10000 : ℝ) < exp (0.25 / 0.02585) := by
  have h9 := exp_nine_gt
  have hx : (9.67 : ℝ) ≤ 0.25 / 0.02585 := by
    rw [le_div_iff₀ (by norm_num)]; norm_num
  have hsplit : exp (0.25 / 0.02585) = exp 9 * exp (0.25 / 0.02585 - 9) := by
    rw [← exp_add]; congr 1; ring
  have hlin : (0.25 / 0.02585 - 9) + 1 ≤ exp (0.25 / 0.02585 - 9) := add_one_le_exp _
  have hpos : (0 : ℝ) < exp 9 := exp_pos 9
  have hy : (1.67 : ℝ) ≤ exp (0.25 / 0.02585 - 9) := by linarith
  rw [hsplit]
  nlinarith [mul_le_mul_of_nonneg_left hy hpos.le]

theorem factor_gt_one (dE kT : ℝ) (hE : 0 < dE) (hT : 0 < kT) : 1 < exp (dE / kT) :=
  one_lt_exp_iff.mpr (div_pos hE hT)

end WikiPhysics.Superinjection
