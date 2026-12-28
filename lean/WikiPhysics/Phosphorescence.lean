import WikiPhysics.Basic

/-!
# Phosphorescence (פוספורסצנציה)

**Experimental axiom:** fraction of singlet excitons formed by electrical injection in Alq₃, `0.22 ± 0.03`
(Baldo et al., Phys. Rev. B 60, 14422, 1999; published error).
* `quarter_within_error_bar`: the spin count `1/4` lies inside the bar (at its edge: the agreement is within one bar);
* `equal_shares_excluded`: `1/2` (one singlet, one triplet, if the three triplet states counted once) lies outside.

Derivations: `singlet_orthogonal` (the singlet combination is orthogonal to the triplet one), `mixing_rate`,
`tail_integral` (a uniform distribution of trap depths gives `(1 − e^{−st})/t`), `detrap_ratio` (the ratio of two waiting
times does not depend on `s`), and bounds for the thermally averaged rate of Ir(ppy)₃
(`all_substates_equal` is the high-temperature limit; at every temperature the rate lies between the slowest and fastest).

Not checked: the exponentials in the table of trap depths (`s = 10⁹ 1/s` is our illustrative choice), the Boltzmann average
at 300 K, and the figure.
* `yield_example`; `glow_peak`: with x = E/(k T) = 23.35 the left side is 0.0723 (the exponential is an input); `second_order`: n = n₀/(1 + A n₀ t) solves n' = −A n².
-/

namespace WikiPhysics.Phosphorescence

open WikiPhysics

noncomputable section

axiom fS : ℝ
axiom fS_measured : (pm 0.22 0.03).mem fS

theorem quarter_within_error_bar : (pm 0.22 0.03).mem (1 / 4) := by
  constructor
  · show (0.22 : ℝ) - 0.03 ≤ 1 / 4
    norm_num
  · show (1 / 4 : ℝ) ≤ 0.22 + 0.03
    norm_num

theorem equal_shares_excluded : fS < 1 / 2 := by
  have h : fS ≤ (0.22 : ℝ) + 0.03 := fS_measured.2
  linarith

/-- coordinates in the basis `↑↑, ↑↓, ↓↑, ↓↓` -/
theorem singlet_orthogonal (r : ℝ) : (0 : ℝ) * 0 + r * r + (-r) * r + 0 * 0 = 0 := by ring

theorem mixing_rate (b tS : ℝ) (hb : b ≠ 0) (ht : tS ≠ 0) : 1 / (b ^ 2 * (1 / tS)) = tS / b ^ 2 := by
  field_simp

theorem mixing_example : (5e-9 : ℝ) / (1e-3) ^ 2 = 5e-3 := by norm_num

/-- `∫₀^s e^{−ut} du = (1 − e^{−st})/t` -/
theorem tail_integral (s t : ℝ) (ht : t ≠ 0) :
    ∫ u in (0 : ℝ)..s, Real.exp (-(u * t)) = (1 - Real.exp (-(s * t))) / t := by
  have h : ∀ x ∈ Set.uIcc (0 : ℝ) s,
      HasDerivAt (fun u : ℝ => -(Real.exp (-(u * t))) / t) (Real.exp (-(x * t))) x := by
    intro x _
    have h1 : HasDerivAt (fun u : ℝ => -(u * t)) (-(1 * t)) x := ((hasDerivAt_id x).mul_const t).neg
    have h2 := (h1.exp.neg).div_const t
    convert h2 using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
    ((Real.continuous_exp.comp (continuous_id.mul continuous_const).neg).intervalIntegrable _ _)]
  simp only [zero_mul, neg_zero, Real.exp_zero]
  field_simp
  ring

/-- waiting time `e^{E/kT}/s` -/
def tau (s E kT : ℝ) : ℝ := Real.exp (E / kT) / s

theorem detrap_ratio (s E1 E2 kT : ℝ) (hs : s ≠ 0) :
    tau s E1 kT / tau s E2 kT = Real.exp (E1 / kT - E2 / kT) := by
  unfold tau
  rw [Real.exp_sub]
  have := Real.exp_pos (E2 / kT)
  field_simp

theorem power_law : (1 : ℝ) / 100 = (1 / 10) * (1 / 10) ∧ ((1 : ℝ) / 10) ^ 10 = 1e-10 := by
  constructor <;> norm_num

/-- thermally averaged rate (1/µs) with weights `w` -/
def rate (w1 w2 w3 : ℝ) : ℝ := (w1 / 116 + w2 / 6.4 + w3 / 0.2) / (w1 + w2 + w3)

theorem rate_between (w1 w2 w3 : ℝ) (h1 : 0 < w1) (h2 : 0 ≤ w2) (h3 : 0 ≤ w3) :
    1 / 116 ≤ rate w1 w2 w3 ∧ rate w1 w2 w3 ≤ 1 / 0.2 := by
  have hs : 0 < w1 + w2 + w3 := by positivity
  unfold rate
  constructor
  · rw [le_div_iff₀ hs]; norm_num; linarith
  · rw [div_le_iff₀ hs]; norm_num; linarith

/-- with the weights 1, 0.913, 0.443 (inputs) the lifetime is close to 1 µs -/
theorem room_temperature : (0.99 : ℝ) < 1 / rate 1 0.913 0.443 ∧ 1 / rate 1 0.913 0.443 < (1.01 : ℝ) := by
  unfold rate; constructor <;> norm_num

theorem all_substates_equal : (0.57 : ℝ) < 1 / rate 1 1 1 ∧ 1 / rate 1 1 1 < (0.59 : ℝ) := by
  unfold rate; constructor <;> norm_num

theorem yield_example : (200 / (200 + 50) : ℝ) = 0.8 ∧ |(200 / (200 + 1e6) : ℝ) - 2e-4| < 1e-6 := by
  constructor
  · norm_num
  · rw [abs_lt]; constructor <;> norm_num
theorem glow_peak : |(0.65 / (8.617e-5 * 323 ^ 2) : ℝ) - 0.0723| < 0.0001 ∧ |(0.65 / (8.617e-5 * 323) : ℝ) - 23.35| < 0.01 := by
  constructor <;> (rw [abs_lt]; constructor <;> norm_num)
theorem second_order (A n0 t : ℝ) (h : 1 + A * n0 * t ≠ 0) :
    HasDerivAt (fun s => n0 * (1 + A * n0 * s)⁻¹) (-A * (n0 * (1 + A * n0 * t)⁻¹) ^ 2) t := by
  have h0 : HasDerivAt (fun s : ℝ => 1 + A * n0 * s) (A * n0) t := by
    have h1 := ((hasDerivAt_id t).const_mul (A * n0)).const_add 1
    simpa using h1
  have h2 := (h0.inv h).const_mul n0
  refine h2.congr_deriv ?_
  rw [div_eq_mul_inv, mul_pow, inv_pow]
  ring

end

end WikiPhysics.Phosphorescence
