import WikiPhysics.Basic

/-!
# Optical lattice (סריג אופטי)

**Experimental axiom**: onset of the superfluid–Mott transition of rubidium in a cubic lattice at 852 nm,
`13 ± 1` recoil energies (Greiner et al. 2002, published error; they quote the range 12(1)–13(1)).

Theory: `U/J = (k a/√2) e^{2√s}` (deep-lattice formulas for `U` and `J`, taken as given) and the mean-field
critical ratio `6 (1+√2)²`; the depth `s` that solves the equation is proved to lie inside the bar.
The scattering length 5.3 nm is a rounded literature value. Monte Carlo gives a lower critical ratio (about 29),
mentioned in the article and not used here.

Also: the standing wave, the minimum behind the mean-field ratio, recoil energy, trap frequency,
time of flight, Bloch period.
-/

namespace WikiPhysics.OpticalLattice

open Real

noncomputable section

/-! ## Standing wave -/

theorem standing_wave (kz wt : ℝ) : Real.cos (kz - wt) + Real.cos (kz + wt) = 2 * Real.cos kz * Real.cos wt := by
  rw [Real.cos_sub, Real.cos_add]; ring
/-- period `λ/2` of the intensity -/
theorem period (x : ℝ) : Real.cos (x + π) ^ 2 = Real.cos x ^ 2 := by rw [Real.cos_add_pi]; ring

/-! ## Mean-field critical ratio -/

/-- `(n+1)/x + n/(1−x) ≥ (√(n+1)+√n)²`, written with `p² = n+1`, `q² = n` -/
theorem lobe (p q x : ℝ) (h0 : 0 < x) (h1 : x < 1) : (p + q) ^ 2 ≤ p ^ 2 / x + q ^ 2 / (1 - x) := by
  have h2 : 0 < 1 - x := by linarith
  rw [div_add_div _ _ h0.ne' h2.ne', le_div_iff₀ (mul_pos h0 h2)]
  nlinarith [sq_nonneg (p * (1 - x) - q * x)]
/-- equality at `x = p/(p+q)` -/
theorem lobe_tip (p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    p ^ 2 / (p / (p + q)) + q ^ 2 / (1 - p / (p + q)) = (p + q) ^ 2 := by
  have h : p + q ≠ 0 := by positivity
  have h2 : 1 - p / (p + q) = q / (p + q) := by first | (field_simp; done) | (field_simp; ring)
  rw [h2]; first | (field_simp; done) | (field_simp; ring)
def ratioC : ℝ := 6 * (1 + √2) ^ 2
theorem ratioC_value : 34.9 < ratioC ∧ ratioC < 35.1 := by
  have h1 : (1.414 : ℝ) < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : √2 < (1.415 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  unfold ratioC
  constructor <;> nlinarith

/-! ## The transition -/

axiom sExp : ℝ
/-- recoil energies -/
axiom sExp_bar : (pm 13 1).mem sExp

/-- `k a/√2` for 852 nm and 5.3 nm: `(k a)² / 2` between `0.0276²` and `0.0277²` -/
theorem prefactor : (0.0276 : ℝ) ^ 2 < (2 * π / 852 * 5.3) ^ 2 / 2 ∧ (2 * π / 852 * 5.3) ^ 2 / 2 < 0.0277 ^ 2 := by
  have h1 := Real.pi_gt_d4; have h2 := Real.pi_lt_d4
  norm_num at h1 h2
  have h3 : (9.869 : ℝ) < π ^ 2 := by nlinarith
  have h4 : π ^ 2 < (9.870 : ℝ) := by nlinarith
  have e : (2 * π / 852 * 5.3) ^ 2 / 2 = π ^ 2 * ((2 / 852 * 5.3) ^ 2 / 2) := by ring
  rw [e]
  constructor <;> norm_num <;> linarith

theorem exp_seven : 1096 < Real.exp 7 ∧ Real.exp 7 < 1097 := by
  have h1 := Real.exp_one_gt_d9; have h2 := Real.exp_one_lt_d9
  have e : Real.exp 7 = Real.exp 1 ^ 7 := by rw [← Real.exp_nat_mul]; norm_num
  rw [e]
  constructor
  · refine lt_trans ?_ (pow_lt_pow_left₀ h1 (by norm_num) (by norm_num : (7:ℕ) ≠ 0))
    norm_num
  · refine lt_trans (pow_lt_pow_left₀ h2 (Real.exp_pos 1).le (by norm_num : (7:ℕ) ≠ 0)) ?_
    norm_num
theorem exp_upper : 1311 < Real.exp 7.2 := by
  have e : Real.exp 7.2 = Real.exp 7 * Real.exp 0.2 := by rw [← Real.exp_add]; norm_num
  have h := Real.add_one_le_exp (0.2 : ℝ)
  have h1 := exp_seven.1
  rw [e]; nlinarith [Real.exp_pos (0.2 : ℝ)]

/-- any depth at which `U/J` reaches the critical ratio lies between 12.2 and 13 -/
theorem mott_depth_within_error_bar (c s : ℝ) (hs : 0 ≤ s) (hc1 : 0.0276 < c) (hc2 : c < 0.0277)
    (h : c * Real.exp (2 * √s) = ratioC) : (pm 13 1).mem s := by
  have hr := ratioC_value
  have hsq := Real.sq_sqrt hs
  have h0 := Real.sqrt_nonneg s
  have a1 : 7 < 2 * √s := by
    by_contra hc
    push_neg at hc
    have h3 := Real.exp_le_exp.mpr hc
    have h4 := exp_seven.2
    have h5 : c * Real.exp (2 * √s) ≤ 0.0277 * 1097 :=
      mul_le_mul hc2.le (by linarith) (Real.exp_pos _).le (by norm_num)
    have : (0.0277 : ℝ) * 1097 < 34.9 := by norm_num
    linarith [hr.1]
  have a2 : 2 * √s < 7.2 := by
    by_contra hc
    push_neg at hc
    have h3 := Real.exp_le_exp.mpr hc
    have h4 := exp_upper
    have h5 : 0.0276 * 1311 ≤ c * Real.exp (2 * √s) :=
      mul_le_mul hc1.le (by linarith) (by norm_num) (by linarith)
    have : (35.1 : ℝ) < 0.0276 * 1311 := by norm_num
    linarith [hr.2]
  constructor
  · show (13 : ℝ) - 1 ≤ s
    nlinarith
  · show s ≤ (13 : ℝ) + 1
    nlinarith

/-! ## Numbers for rubidium-87 -/

def mRb : ℝ := 86.909 * 1.66054e-27
theorem recoil : |h / (2 * mRb * (852e-9) ^ 2) - 3162| < 2 := by unfold h mRb; rw [abs_lt]; constructor <;> norm_num
theorem recoil_temperature : |h ^ 2 / (2 * mRb * (852e-9) ^ 2) / kB * 1e9 - 151.8| < 0.1 := by
  unfold h mRb kB; rw [abs_lt]; constructor <;> norm_num
/-- `½ m ω² = V₀ k²` and `E_R = ħ²k²/2m` give `(ħω)² = 4 V₀ E_R` -/
theorem trap_frequency (m w V k hb : ℝ) (hm : m ≠ 0) (hw : 1 / 2 * m * w ^ 2 = V * k ^ 2) :
    (hb * w) ^ 2 = 4 * V * (hb ^ 2 * k ^ 2 / (2 * m)) := by
  have h2 : w ^ 2 = 2 * V * k ^ 2 / m := by rw [eq_div_iff hm]; linarith
  rw [mul_pow, h2]; ring
theorem fringe : |2 * h / (mRb * 852e-9) * 0.015 - 1.617e-4| < 0.001e-4 := by
  unfold h mRb; rw [abs_lt]; constructor <;> norm_num
theorem bloch_period : |h / (mRb * 9.81 * 426e-9) - 1.10e-3| < 0.01e-3 := by
  unfold h mRb; rw [abs_lt]; constructor <;> norm_num
theorem clock_height : |9.81 * 0.01 / c ^ 2 - 1.09e-18| < 0.01e-18 := by unfold c; rw [abs_lt]; constructor <;> norm_num

end

end WikiPhysics.OpticalLattice
