import WikiPhysics.Basic

/-!
# Semiconductor device fabrication (ייצור התקני מוליכים למחצה)

**Experimental axiom**: yield of a 100 mm² chip in TSMC's 5 nm process as reported in 2019, 32 %; the bar
±0.5 % is the rounding of the reported figure (ours). The defect density is calibrated on the other reported
number, 80 % for 17.92 mm².
* Murphy's model gives a yield inside the bar; the Poisson model gives less than 29 %, outside.
  The reported second figure may itself come from such a model, so this is a consistency check.

Also: lithographic resolution, the Deal–Grove equation (from the flux balance) with a worked hour of dry and
steam oxidation, silicon consumption, implantation peak, dies per wafer, compound yield of 500 steps.
The Deal–Grove constants are published fit values.
-/

namespace WikiPhysics.SemiconductorFabrication

open Real

noncomputable section

/-! ## Yield -/

axiom Y100 : ℝ
axiom Y100_bar : (pm 0.32 0.005).mem Y100
/-- `x = A D` -/
def murphy (x : ℝ) : ℝ := ((1 - Real.exp (-x)) / x) ^ 2

theorem exp_bounds (x lo hi : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1)
    (hlo : lo ≤ ∑ m ∈ Finset.range 7, x ^ m / m.factorial)
    (hhi : (∑ m ∈ Finset.range 7, x ^ m / m.factorial) + x ^ 7 * (7 + 1) / (Nat.factorial 7 * 7) ≤ hi) :
    lo ≤ Real.exp x ∧ Real.exp x ≤ hi := by
  refine ⟨le_trans hlo (Real.sum_le_exp_of_nonneg h0 7), le_trans ?_ hhi⟩
  have := Real.exp_bound' h0 h1 (n := 7) (by norm_num)
  exact_mod_cast this

theorem small_exp : 0.7965 < Real.exp (-0.2274) ∧ Real.exp (-0.2274) < 0.7967 := by
  have h := exp_bounds 0.2274 1.25533 1.25534 (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have hp : Real.exp (0.2274 : ℝ) * Real.exp (-0.2274) = 1 := by rw [← Real.exp_add]; norm_num
  have h0 := Real.exp_pos (-0.2274 : ℝ)
  constructor
  · by_contra hc; push_neg at hc
    nlinarith [mul_le_mul h.2 hc h0.le (by norm_num : (0:ℝ) ≤ 1.25534)]
  · by_contra hc; push_neg at hc
    nlinarith [mul_le_mul h.1 hc (by norm_num : (0:ℝ) ≤ 0.7967) (Real.exp_pos (0.2274:ℝ)).le]
theorem calibration : |murphy 0.2274 - 0.8| < 0.001 := by
  have h := small_exp
  have a : 0.8939 < (1 - Real.exp (-0.2274)) / 0.2274 := by rw [lt_div_iff₀ (by norm_num)]; norm_num; linarith [h.2]
  have b : (1 - Real.exp (-0.2274)) / 0.2274 < 0.89495 := by rw [div_lt_iff₀ (by norm_num)]; norm_num; linarith [h.1]
  unfold murphy
  rw [abs_lt]; constructor <;> nlinarith
/-- `D = 0.2274/0.1792 = 1.269` per cm² -/
theorem density : |(0.2274 : ℝ) / 0.1792 - 1.269| < 0.0001 := by rw [abs_lt]; constructor <;> norm_num

theorem large_exp : 0.2805 < Real.exp (-1.269) ∧ Real.exp (-1.269) < 0.2816 := by
  have h := exp_bounds 0.269 1.3086 1.3087 (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have e1 := Real.exp_one_gt_d9; have e2 := Real.exp_one_lt_d9
  norm_num at e1 e2
  have hq : Real.exp (1.269 : ℝ) = Real.exp 1 * Real.exp 0.269 := by rw [← Real.exp_add]; norm_num
  have hl : 3.5571 < Real.exp (1.269 : ℝ) := by
    rw [hq]; nlinarith [h.1, Real.exp_pos (1 : ℝ), Real.exp_pos (0.269 : ℝ)]
  have hu : Real.exp (1.269 : ℝ) < 3.5576 := by
    rw [hq]; nlinarith [h.2, Real.exp_pos (1 : ℝ), Real.exp_pos (0.269 : ℝ)]
  have hp : Real.exp (1.269 : ℝ) * Real.exp (-1.269) = 1 := by rw [← Real.exp_add]; norm_num
  have h0 := Real.exp_pos (-1.269 : ℝ)
  constructor
  · by_contra hc; push_neg at hc
    nlinarith [mul_le_mul hu.le hc h0.le (by norm_num : (0:ℝ) ≤ 3.5576)]
  · by_contra hc; push_neg at hc
    nlinarith [mul_le_mul hl.le hc (by norm_num : (0:ℝ) ≤ 0.2816) (Real.exp_pos (1.269:ℝ)).le]
theorem murphy_within_error_bar : (pm 0.32 0.005).mem (murphy 1.269) := by
  have h := large_exp
  have a : 0.566 < (1 - Real.exp (-1.269)) / 1.269 := by rw [lt_div_iff₀ (by norm_num)]; norm_num; linarith [h.2]
  have b : (1 - Real.exp (-1.269)) / 1.269 < 0.5672 := by rw [div_lt_iff₀ (by norm_num)]; norm_num; linarith [h.1]
  unfold murphy
  constructor
  · show (0.32 : ℝ) - 0.005 ≤ _
    nlinarith
  · show _ ≤ (0.32 : ℝ) + 0.005
    nlinarith
/-- Poisson: `Y = 0.8^(100/17.92)`, and `100/17.92 > 5.58`; bounded by `0.8^5 · 0.8^(1/2) ` -/
theorem poisson_outside_error_bar (Y : ℝ) (hY : 0 < Y) (h : Y ^ 2 ≤ (0.8 : ℝ) ^ 11) : Y < Y100 := by
  have h1 : (0.32 : ℝ) - 0.005 ≤ Y100 := Y100_bar.1
  have h2 : Y < 0.315 := lt_of_pow_lt_pow_left₀ 2 (by norm_num) (lt_of_le_of_lt h (by norm_num))
  norm_num at h1 h2; linarith
theorem area_ratio : (11 : ℝ) / 2 < 100 / 17.92 := by norm_num
theorem compound : 0.60 < (0.999 : ℝ) ^ 500 ∧ (0.999 : ℝ) ^ 500 < 0.61 ∧ 0.95 < (0.9999 : ℝ) ^ 500 := by
  have e1 : (0.999 : ℝ) ^ 500 = ((0.999 : ℝ) ^ 100) ^ 5 := by rw [← pow_mul]
  have e2 : (0.9999 : ℝ) ^ 500 = ((0.9999 : ℝ) ^ 100) ^ 5 := by rw [← pow_mul]
  have a1 : (0.9047 : ℝ) < (0.999 : ℝ) ^ 100 := by norm_num
  have a2 : (0.999 : ℝ) ^ 100 < (0.9049 : ℝ) := by norm_num
  have a3 : (0.99 : ℝ) < (0.9999 : ℝ) ^ 100 := by norm_num
  have b1 : (0.60 : ℝ) < 0.9047 ^ 5 := by norm_num
  have b2 : (0.9049 : ℝ) ^ 5 < 0.61 := by norm_num
  have b3 : (0.95 : ℝ) < 0.99 ^ 5 := by norm_num
  rw [e1, e2]
  exact ⟨lt_trans b1 (pow_lt_pow_left₀ a1 (by norm_num) (by norm_num)),
    lt_trans (pow_lt_pow_left₀ a2 (by positivity) (by norm_num)) b2,
    lt_trans b3 (pow_lt_pow_left₀ a3 (by norm_num) (by norm_num))⟩

/-! ## Lithography -/

theorem lines : |(0.28 : ℝ) * 193 / 1.35 - 40.0| < 0.1 ∧ |(0.40 : ℝ) * 13.5 / 0.33 - 16.4| < 0.1 ∧
    |(0.33 : ℝ) * 13.5 / 0.55 - 8.1| < 0.01 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [abs_lt] <;> constructor <;> norm_num
/-- `λ/P = 2 NA` gives half pitch `λ/(4 NA)` -/
theorem half_pitch (l P NA : ℝ) (hP : P ≠ 0) (hN : NA ≠ 0) (h : l / P = 2 * NA) : P / 2 = 1 / 4 * (l / NA) := by
  rw [div_eq_iff hP] at h; rw [h]; field_simp; ring
theorem focus_depth : |(193 : ℝ) / 1.35 ^ 2 - 106| < 0.2 := by rw [abs_lt]; constructor <;> norm_num
theorem transistor_side : |((76.4 : ℝ) * 1e-6) ^ 2 * 1.713e8 - 1| < 0.001 := by rw [abs_lt]; constructor <;> norm_num

/-! ## Oxidation -/

/-- equal diffusion and reaction fluxes -/
theorem interface (D k x C0 Ci : ℝ) (hx : 0 < x) (hD : 0 < D) (hk : 0 < k) (h : D * (C0 - Ci) / x = k * Ci) :
    Ci = C0 / (1 + k * x / D) := by
  rw [div_eq_iff hx.ne'] at h
  have hp : 1 + k * x / D ≠ 0 := by positivity
  rw [eq_div_iff hp]
  field_simp
  linarith
/-- `x² + A x = B t` differentiates to the growth law -/
theorem deal_grove (x : ℝ → ℝ) (t A B v : ℝ) (hx : HasDerivAt x v t) (hp : 2 * x t + A ≠ 0)
    (h : HasDerivAt (fun s => x s ^ 2 + A * x s) B t) : v = B / (2 * x t + A) := by
  have h2 := (hx.pow 2).add (hx.const_mul A)
  have h3 := h.unique h2
  rw [eq_div_iff hp, h3]
  simp; ring
theorem dry_hour (x : ℝ) (hx : 0 < x) (h : x ^ 2 + 0.165 * x = 0.0117 * 1.37) : 0.068 < x ∧ x < 0.069 := by
  constructor <;> nlinarith
theorem steam_hour (x : ℝ) (hx : 0 < x) (h : x ^ 2 + 0.226 * x = 0.287) : 0.434 < x ∧ x < 0.435 := by
  constructor <;> nlinarith
theorem consumed : |(12.06 : ℝ) / 27.2 - 0.443| < 0.001 := by rw [abs_lt]; constructor <;> norm_num

/-! ## Wafers and doping -/

theorem dies : 706 < π * 300 ^ 2 / (4 * 100) ∧ π * 300 ^ 2 / (4 * 100) < 707 := by
  have h1 := Real.pi_gt_d4; have h2 := Real.pi_lt_d4
  norm_num at h1 h2
  constructor <;> linarith
/-- peak concentration: `1/√(2π) = 0.3989`, dose 10¹³, width 0.07 μm -/
theorem implant : |(0.3989 : ℝ) * 1e13 / 0.07e-4 - 5.7e17| < 0.01e17 := by rw [abs_lt]; constructor <;> norm_num
theorem dilution : |(5.0e22 : ℝ) / 5.7e17 - 87700| < 100 := by rw [abs_lt]; constructor <;> norm_num

end

end WikiPhysics.SemiconductorFabrication
