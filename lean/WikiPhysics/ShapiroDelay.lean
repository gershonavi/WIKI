import WikiPhysics.Basic

/-!
# Shapiro time delay (השהיית שפירו)

* The antiderivative: `d/dx ln(x + √(x² + b²)) = 1/√(x² + b²)` for `b ≠ 0`.
* `(r − x)(r + x) = b²`, used to rewrite the logarithm.
* The delay of a signal grazing the Sun on the way to Venus and back: 232–234 μs.
* The logarithm: `17 log 2 < log(1.338·10⁵) < 17 log 2 + 0.021`.
* Doubling `b` lowers the round-trip delay by 27.3 μs; the frequency shift of Cassini; plasma delays.
* Brans–Dicke: `1 − (1+ω)/(2+ω) = 1/(2+ω)` and the bound `ω > 39 998`.

**Experimental axioms** (published values and bars, quoted from memory):
Cassini 2003, `γ − 1 = (2.1 ± 2.3)·10⁻⁵`; the range parameter of PSR J0737−3039 (2006),
`r = 6.21 ± 0.33 μs`. `gr_within_error_bar` (γ = 1 lies inside), `time_only_excluded` (γ = 0, only time
dilation, is excluded), `pulsar_range_within_error_bar`.
Not checked: the metric, Fermat's principle, the orbital geometry of the pulsar formula.
-/

namespace WikiPhysics.ShapiroDelay

open Real

noncomputable section

theorem antiderivative (b x : ℝ) (hb : b ≠ 0) :
    HasDerivAt (fun x => Real.log (x + √(x ^ 2 + b ^ 2))) (1 / √(x ^ 2 + b ^ 2)) x := by
  have hb2 : 0 < b ^ 2 := by positivity
  have hpos : 0 < x ^ 2 + b ^ 2 := by positivity
  have hs : 0 < √(x ^ 2 + b ^ 2) := Real.sqrt_pos.2 hpos
  have hsq : √(x ^ 2 + b ^ 2) ^ 2 = x ^ 2 + b ^ 2 := Real.sq_sqrt hpos.le
  have hsum : 0 < x + √(x ^ 2 + b ^ 2) := by
    have h1 : |x| < √(x ^ 2 + b ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
    have := neg_abs_le x
    linarith
  have h1 : HasDerivAt (fun x : ℝ => x ^ 2 + b ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).add_const (b ^ 2)
  have h2 := h1.sqrt hpos.ne'
  have h3 : HasDerivAt (fun y : ℝ => y + √(y ^ 2 + b ^ 2)) (1 + 2 * x / (2 * √(x ^ 2 + b ^ 2))) x :=
    (hasDerivAt_id' x).add h2
  have h4 := h3.log hsum.ne'
  have e1 : 2 * x / (2 * √(x ^ 2 + b ^ 2)) = x / √(x ^ 2 + b ^ 2) :=
    mul_div_mul_left _ _ two_ne_zero
  have e2 : (1 + x / √(x ^ 2 + b ^ 2)) * √(x ^ 2 + b ^ 2) = x + √(x ^ 2 + b ^ 2) := by
    rw [add_mul, div_mul_cancel₀ _ hs.ne']; ring
  have e3 : 1 / √(x ^ 2 + b ^ 2) =
      (1 + 2 * x / (2 * √(x ^ 2 + b ^ 2))) / (x + √(x ^ 2 + b ^ 2)) := by
    rw [e1, div_eq_div_iff hs.ne' hsum.ne', e2, one_mul]
  rw [e3]; exact h4

theorem conjugate (b x r : ℝ) (h : r ^ 2 = x ^ 2 + b ^ 2) : (r - x) * (r + x) = b ^ 2 := by
  nlinarith

/-! ## Venus -/

theorem ratio_venus : |4 * (1.496e11 : ℝ) * 1.082e11 / (6.957e8) ^ 2 - 1.338e5| < 40 := by
  rw [abs_lt]; constructor <;> norm_num

theorem log_venus : 17 * Real.log 2 < Real.log 1.338e5 ∧
    Real.log 1.338e5 < 17 * Real.log 2 + 0.021 := by
  have h17 : Real.log ((2 : ℝ) ^ 17) = 17 * Real.log 2 := by
    rw [Real.log_pow]; norm_num
  constructor
  · rw [← h17]; apply Real.log_lt_log (by positivity); norm_num
  · have e1 : (1.338e5 : ℝ) = 2 ^ 17 * (1.338e5 / 2 ^ 17) := by norm_num
    rw [e1, Real.log_mul (by positivity) (by positivity), h17]
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1.338e5 / 2 ^ 17 by positivity)
    have : (1.338e5 : ℝ) / 2 ^ 17 - 1 < 0.021 := by norm_num
    linarith

/-- round trip in microseconds, `GM/c³ = 4.925 μs`, `γ = 1` -/
theorem delay_venus : 232 < 4 * 4.925 * Real.log 1.338e5 ∧ 4 * 4.925 * Real.log 1.338e5 < 234 := by
  obtain ⟨a, b⟩ := log_venus
  have h1 := Real.log_two_gt_d9; have h2 := Real.log_two_lt_d9
  constructor <;> linarith

theorem doubling_b : 27.2 < 4 * 4.925 * (2 * Real.log 2) ∧ 4 * 4.925 * (2 * Real.log 2) < 27.4 := by
  have h1 := Real.log_two_gt_d9; have h2 := Real.log_two_lt_d9
  constructor <;> linarith

theorem cassini_shift : |(8 : ℝ) * 4.925e-6 * 3e4 / 1.11e9 - 1.06e-9| < 1e-11 := by
  rw [abs_lt]; constructor <;> norm_num
theorem plasma_low : |(40.3 : ℝ) * 1e20 / (2.998e8 * (2.3e9) ^ 2) - 2.54e-6| < 1e-8 := by
  rw [abs_lt]; constructor <;> norm_num
theorem plasma_high : |(40.3 : ℝ) * 1e20 / (2.998e8 * (8.4e9) ^ 2) - 1.9e-7| < 1e-9 := by
  rw [abs_lt]; constructor <;> norm_num

/-! ## The parameter γ -/

axiom γ : ℝ
axiom γ_bar : (pm 2.1e-5 2.3e-5).mem (γ - 1)

theorem gr_within_error_bar : (pm 2.1e-5 2.3e-5).mem ((1 : ℝ) - 1) := by constructor <;> norm_num
theorem time_only_excluded : (0 : ℝ) < γ := by
  have h := γ_bar.1; norm_num at h; linarith

theorem brans_dicke (w : ℝ) (h : 2 + w ≠ 0) : 1 - (1 + w) / (2 + w) = 1 / (2 + w) := by
  field_simp; ring
theorem brans_dicke_bound (w : ℝ) (h : 0 < 2 + w) (hb : 1 / (2 + w) < 2.5e-5) : 39998 < w := by
  rw [div_lt_iff₀ h] at hb; norm_num at hb; linarith

/-! ## Binary pulsars -/

axiom r_psr : ℝ
axiom r_psr_bar : (pm 6.21 0.33).mem r_psr
theorem pulsar_range_within_error_bar : (pm 6.21 0.33).mem (4.925 * 1.249) := by
  constructor <;> norm_num

theorem sn1987a : (3 : ℝ) / (150 * 24) < 0.00084 := by norm_num
theorem gw170817 : (1.7 : ℝ) / 8.64e7 < 2e-8 := by norm_num

end

end WikiPhysics.ShapiroDelay
