import WikiPhysics.Basic

/-!
# Boltzmann constant — קבוע בולצמן

* Measured values (axioms, published standard uncertainties, in 10⁻²³ J/K): CODATA 2014 1.38064852(79) and
  CODATA 2017 1.38064903(51); and Moldover et al. 1988, R = 8.314471(15) J/(mol K).
* `exact_within_error_bar_2014`, `exact_within_error_bar_2017`, `gas_constant_within_error_bar`: the value
  fixed in 2019 (kB of WikiPhysics.Basic, and R = kB·N_A) lies inside each bar. This is by design of the 2019
  redefinition, and is a check of the entered numbers, not a prediction.
* `planck_1900`: 1.346 is 2.5% low. `thermal_energy`, `one_eV`: kT at 300 K is between 25.85 and 25.86 meV;
  1 eV corresponds to between 11604.5 and 11604.6 K.
* `kinetic`: PV = ⅓Nm⟨v²⟩ and PV = NkT give ½m⟨v²⟩ = 3/2 kT. `nitrogen_rms`: between 516 and 518 m/s.
* `entropy_additive`: k ln(W₁W₂) = k ln W₁ + k ln W₂. `doubling`: k ln 2^N = N k ln 2.
* `exponential_rule`: e^{−βE₁}·e^{−βE₂} = e^{−β(E₁+E₂)} (the converse, uniqueness, is not proved).
-/

namespace WikiPhysics.BoltzmannConstant

noncomputable section

axiom k2014 : ℝ
axiom k2014_bar : 1.38064852 - 0.00000079 ≤ k2014 ∧ k2014 ≤ 1.38064852 + 0.00000079
axiom k2017 : ℝ
axiom k2017_bar : 1.38064903 - 0.00000051 ≤ k2017 ∧ k2017 ≤ 1.38064903 + 0.00000051
axiom R1988 : ℝ
axiom R1988_bar : 8.314471 - 0.000015 ≤ R1988 ∧ R1988 ≤ 8.314471 + 0.000015

theorem exact_within_error_bar_2014 :
    1.38064852 - 0.00000079 ≤ kB * 1e23 ∧ kB * 1e23 ≤ 1.38064852 + 0.00000079 := by
  unfold kB; constructor <;> norm_num

theorem exact_within_error_bar_2017 :
    1.38064903 - 0.00000051 ≤ kB * 1e23 ∧ kB * 1e23 ≤ 1.38064903 + 0.00000051 := by
  unfold kB; constructor <;> norm_num

theorem gas_constant_within_error_bar : 8.314471 - 0.000015 ≤ R ∧ R ≤ 8.314471 + 0.000015 := by
  unfold R kB NA; constructor <;> norm_num

theorem planck_1900 : 0.025 < (kB * 1e23 - 1.346) / (kB * 1e23) ∧
    (kB * 1e23 - 1.346) / (kB * 1e23) < 0.0252 := by
  unfold kB; constructor <;> norm_num

theorem thermal_energy : 0.02585 < kB * 300 / e ∧ kB * 300 / e < 0.02586 := by
  unfold kB e; constructor <;> norm_num

theorem one_eV : 11604.5 < e / kB ∧ e / kB < 11604.6 := by
  unfold kB e; constructor <;> norm_num

theorem kinetic (N m v2 k T : ℝ) (hN : N ≠ 0) (h : N * m * v2 / 3 = N * k * T) :
    1 / 2 * m * v2 = 3 / 2 * k * T := by
  have : N * (m * v2 / 3) = N * (k * T) := by linarith
  have := mul_left_cancel₀ hN this
  linarith

theorem nitrogen_rms : 516 < Real.sqrt (3 * kB * 300 * NA / 0.028014) ∧
    Real.sqrt (3 * kB * 300 * NA / 0.028014) < 518 := by
  unfold kB NA
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem entropy_additive (k W1 W2 : ℝ) (h1 : 0 < W1) (h2 : 0 < W2) :
    k * Real.log (W1 * W2) = k * Real.log W1 + k * Real.log W2 := by
  rw [Real.log_mul h1.ne' h2.ne']; ring

theorem doubling (k : ℝ) (N : ℕ) : k * Real.log (2 ^ N) = N * (k * Real.log 2) := by
  rw [Real.log_pow]; ring

theorem exponential_rule (b E1 E2 : ℝ) :
    Real.exp (-b * E1) * Real.exp (-b * E2) = Real.exp (-b * (E1 + E2)) := by
  rw [← Real.exp_add]; congr 1; ring

end

end WikiPhysics.BoltzmannConstant
